{
'use strict';
// three.js hides an object only when visible===false; effect flags are 0/1, so coerce every assignment to a real boolean
try{const P=THREE.Object3D&&THREE.Object3D.prototype;if(P&&!Object.getOwnPropertyDescriptor(P,'visible'))Object.defineProperty(P,'visible',{configurable:true,get(){return this._vis!==false},set(v){this._vis=!!v}})}catch(e){}
// ================= helpers =================
const D2R=Math.PI/180,R2D=180/Math.PI,TAU=Math.PI*2;
const RE=6371,AU=149597870.7,RSUN=109.2,RMOON=0.2727,MU=398600.4418,CKMS=299792.458;
const $=s=>document.querySelector(s),$$=s=>[...document.querySelectorAll(s)];
const clamp=(x,a,b)=>Math.min(b,Math.max(a,x));
const n360=x=>((x%360)+360)%360,n180=x=>n360(x+180)-180;
const smooth=(a,b,x)=>{const t=clamp((x-a)/(b-a),0,1);return t*t*(3-2*t)};
const LANGS=['pl','en','de','es','fr','uk'];
const LNAMES={pl:'Polski',en:'English',de:'Deutsch',es:'Español',fr:'Français',uk:'Українська'};
function pickLang(){try{const s=localStorage.getItem('globus.lang');if(LANGS.includes(s))return s}catch(e){}
 const ls=navigator.languages&&navigator.languages.length?navigator.languages:[navigator.language||'en'];
 for(const l of ls){const b=String(l).toLowerCase().split('-')[0];if(LANGS.includes(b))return b}return 'en'}
let L=pickLang();
const t=k=>{const d=I18N[L];return d&&d[k]!=null?d[k]:(I18N.en[k]!=null?I18N.en[k]:k)};
const pick=s=>{const a=s.split('|');return a[LANGS.indexOf(L)]||a[1]||a[0]};
const nf=(x,d=0)=>Number(x).toLocaleString(L,{minimumFractionDigits:d,maximumFractionDigits:d});
const fdate=(ms,o)=>{try{return new Intl.DateTimeFormat(L,o).format(new Date(ms))}catch(e){return new Date(ms).toISOString()}};
const fUTC=ms=>fdate(ms,{dateStyle:'medium',timeStyle:'short',timeZone:'UTC'})+' UTC';
const fHM=h=>{h=((h%24)+24)%24;let H=Math.floor(h),M=Math.round((h-H)*60);if(M===60){H=(H+1)%24;M=0}return H+':'+String(M).padStart(2,'0')};
const fDur=s=>{if(s<60)return nf(s,1)+' s';const h=Math.floor(s/3600),m=Math.round((s-h*3600)/60);return h?`${h} h ${m} min`:`${m} min`};
const esc=s=>String(s).replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
function rng(seed){return()=>{seed|=0;seed=seed+0x6D2B79F5|0;let q=Math.imul(seed^seed>>>15,1|seed);q=q+Math.imul(q^q>>>7,61|q)^q;return((q^q>>>14)>>>0)/4294967296}}
function cnv(w,h){const c=document.createElement('canvas');c.width=w;c.height=h;return c}
function makeNoise(seed,gx,gy,oct){const r=rng(seed),Ls=[];for(let o=0;o<oct;o++){const X=gx<<o,Y=gy<<o,a=new Float32Array(X*(Y+1));for(let i=0;i<a.length;i++)a[i]=r();Ls.push([X,Y,a])}
 return(u,v)=>{let s=0,amp=.5,tot=0;for(const[X,Y,a]of Ls){const x=u*X,y=v*Y,i0=Math.floor(x),j0=Math.min(Math.floor(y),Y-1),fx=x-i0,fy=y-j0,sx=fx*fx*(3-2*fx),sy=fy*fy*(3-2*fy),i=((i0%X)+X)%X,i1=(i+1)%X,r0=j0*X,r1=r0+X;
  const v0=a[r0+i]+(a[r0+i1]-a[r0+i])*sx,v1=a[r1+i]+(a[r1+i1]-a[r1+i])*sx;s+=amp*(v0+(v1-v0)*sy);tot+=amp;amp*=.5}return s/tot}}
function paint(w,h,fn){const c=cnv(w,h),x=c.getContext('2d'),im=x.createImageData(w,h),d=im.data,o=[0,0,0,255];let k=0;
 for(let j=0;j<h;j++){const v=(j+.5)/h;for(let i=0;i<w;i++){o[3]=255;fn((i+.5)/w,v,o);d[k]=o[0];d[k+1]=o[1];d[k+2]=o[2];d[k+3]=o[3];k+=4}}x.putImageData(im,0,0);return c}

// ================= astronomy =================
// ===== high-accuracy Sun & Moon (Meeus, Astronomical Algorithms ch. 25 & 47) with Delta T =====
const DT_TAB=[[1900,-2.7],[1910,10.4],[1920,21.2],[1930,24.0],[1940,24.3],[1950,29.1],[1960,33.1],[1970,40.2],[1980,50.5],[1990,56.9],[2000,63.8],[2005,64.7],[2010,66.1],[2015,67.6],[2020,69.4],[2025,69.1],[2030,69.6],[2050,72.5]];
function deltaT(ms){const y=1970+ms/31557600000;if(y<1900||y>2050){const u=(y-1820)/100;return -20+32*u*u}for(let i=1;i<DT_TAB.length;i++)if(y<=DT_TAB[i][0]){const a=DT_TAB[i-1],b=DT_TAB[i];return a[1]+(b[1]-a[1])*(y-a[0])/(b[0]-a[0])}return 72.5}
const dJ=ms=>ms/864e5+2440587.5-2451545;
const dTT=ms=>dJ(ms)+deltaT(ms)/86400;
function sunEcl(ms){const T=dTT(ms)/36525,L0=280.46646+36000.76983*T+.0003032*T*T,M=(357.52911+35999.05029*T-.0001537*T*T)*D2R,e=.016708634-.000042037*T;
 const C=(1.914602-.004817*T-.000014*T*T)*Math.sin(M)+(.019993-.000101*T)*Math.sin(2*M)+.000289*Math.sin(3*M),nu=M+C*D2R,R=1.000001018*(1-e*e)/(1+e*Math.cos(nu)),Om=(125.04-1934.136*T)*D2R;
 return{lam:n360(L0+C-.00569-.00478*Math.sin(Om)),R,eps:23.439291111-.013004167*T+.00256*Math.cos(Om)}}
const MLT=[[0,0,1,0,6288774,-20905355],[2,0,-1,0,1274027,-3699111],[2,0,0,0,658314,-2955968],[0,0,2,0,213618,-569925],[0,1,0,0,-185116,48888],[0,0,0,2,-114332,-3149],[2,0,-2,0,58793,246158],[2,-1,-1,0,57066,-152138],[2,0,1,0,53322,-170733],[2,-1,0,0,45758,-204586],
[0,1,-1,0,-40923,-129620],[1,0,0,0,-34720,108743],[0,1,1,0,-30383,104755],[2,0,0,-2,15327,10321],[0,0,1,2,-12528,0],[0,0,1,-2,10980,79661],[4,0,-1,0,10675,-34782],[0,0,3,0,10034,-23210],[4,0,-2,0,8548,-21636],[2,1,-1,0,-7888,24208],
[2,1,0,0,-6766,30824],[1,0,-1,0,-5163,-8379],[1,1,0,0,4987,-16675],[2,-1,1,0,4036,-12831],[2,0,2,0,3994,-10445],[4,0,0,0,3861,-11650],[2,0,-3,0,3665,14403],[0,1,-2,0,-2689,-7003],[2,0,-1,2,-2602,0],[2,-1,-2,0,2390,10056],
[1,0,1,0,-2348,6322],[2,-2,0,0,2236,-9884],[0,1,2,0,-2120,5751],[0,2,0,0,-2069,0],[2,-2,-1,0,2048,-4950],[2,0,1,-2,-1773,4130],[2,0,0,2,-1595,0],[4,-1,-1,0,1215,-3958],[0,0,2,2,-1110,0],[3,0,-1,0,-892,3258],
[2,1,1,0,-810,2616],[4,-1,-2,0,759,-1897],[0,2,-1,0,-713,-2117],[2,2,-1,0,-700,2354],[2,1,-2,0,691,0],[2,-1,0,-2,596,0],[4,0,1,0,549,-1423],[0,0,4,0,537,-1117],[4,-1,0,0,520,-1571],[1,0,-2,0,-487,-1739],
[2,1,0,-2,-399,0],[0,0,2,-2,-381,-4421],[1,1,1,0,351,0],[3,0,-2,0,-340,0],[4,0,-3,0,330,0],[2,-1,2,0,327,0],[0,2,1,0,-323,1165],[1,1,-1,0,299,0],[2,0,3,0,294,0],[2,0,-1,-2,0,8752]];
const MBT=[[0,0,0,1,5128122],[0,0,1,1,280602],[0,0,1,-1,277693],[2,0,0,-1,173237],[2,0,-1,1,55413],[2,0,-1,-1,46271],[2,0,0,1,32573],[0,0,2,1,17198],[2,0,1,-1,9266],[0,0,2,-1,8822],
[2,-1,0,-1,8216],[2,0,-2,-1,4324],[2,0,1,1,4200],[2,1,0,-1,-3359],[2,-1,-1,1,2463],[2,-1,0,1,2211],[2,-1,-1,-1,2065],[0,1,-1,-1,-1870],[4,0,-1,-1,1828],[0,1,0,1,-1794],
[0,0,0,3,-1749],[0,1,-1,1,-1565],[1,0,0,1,-1491],[0,1,1,1,-1475],[0,1,1,-1,-1410],[0,1,0,-1,-1344],[1,0,0,-1,-1335],[0,0,3,1,1107],[4,0,0,-1,1021],[4,0,-1,1,833],
[0,0,1,-3,777],[4,0,-2,1,671],[2,0,0,-3,607],[2,0,2,-1,596],[2,-1,1,-1,491],[2,0,-2,1,-451],[0,0,3,-1,439],[2,0,2,1,422],[2,0,-3,-1,421],[2,1,-1,1,-366],
[2,1,0,1,-351],[4,0,0,1,331],[2,-1,1,1,315],[2,-2,0,-1,302],[0,0,1,3,-283],[2,1,1,-1,-229],[1,1,0,-1,223],[1,1,0,1,223],[0,1,-2,-1,-220],[2,1,-1,-1,-220],
[1,0,1,1,-185],[2,-1,-2,-1,181],[0,1,2,1,-177],[4,0,-2,-1,176],[4,-1,-1,-1,166],[1,0,1,-1,-164],[4,0,1,-1,132],[1,0,-1,-1,-119],[4,-1,0,-1,115],[2,-2,0,1,107]];
function moonEcl(ms){const T=dTT(ms)/36525,T2=T*T,T3=T2*T,r=D2R;
 const Lp=218.3164477+481267.88123421*T-.0015786*T2+T3/538841,D=297.8501921+445267.1114034*T-.0018819*T2+T3/545868,M=357.5291092+35999.0502909*T-.0001536*T2+T3/24490000,
  Mp=134.9633964+477198.8675055*T+.0087414*T2+T3/69699,F=93.272095+483202.0175233*T-.0036539*T2-T3/3526000,A1=119.75+131.849*T,A2=53.09+479264.29*T,A3=313.45+481266.484*T,E=1-.002516*T-.0000074*T2;
 let sl=0,sr=0,sb=0;
 for(const q of MLT){const a=(q[0]*D+q[1]*M+q[2]*Mp+q[3]*F)*r,e=q[1]===0?1:(q[1]===1||q[1]===-1)?E:E*E;sl+=q[4]*e*Math.sin(a);sr+=q[5]*e*Math.cos(a)}
 for(const q of MBT){const a=(q[0]*D+q[1]*M+q[2]*Mp+q[3]*F)*r,e=q[1]===0?1:(q[1]===1||q[1]===-1)?E:E*E;sb+=q[4]*e*Math.sin(a)}
 sl+=3958*Math.sin(A1*r)+1962*Math.sin((Lp-F)*r)+318*Math.sin(A2*r);
 sb+=-2235*Math.sin(Lp*r)+382*Math.sin(A3*r)+175*Math.sin((A1-F)*r)+175*Math.sin((A1+F)*r)+127*Math.sin((Lp-Mp)*r)-115*Math.sin((Lp+Mp)*r);
 const Om=125.04452-1934.136261*T;
 return{lam:n360(Lp+sl/1e6-.00478*Math.sin(Om*r)),bet:sb/1e6,km:385000.56+sr/1000,node:n360(Om)}}
const gmst=ms=>{const d=dJ(ms),T=d/36525;return n360(280.46061837+360.98564736629*d+.000387933*T*T-.00478*Math.sin((125.04-1934.136*T)*D2R)*.9175)};
// ===== eclipse geometry & finder =====
const RE_EQ=6378.14,RM_RE=1737.4/6378.14;
function eclVec(ms){const s=sunEcl(ms),m=moonEcl(ms),f=(lam,bet,r)=>{const l=lam*D2R,b=bet*D2R;return[r*Math.cos(b)*Math.cos(l),r*Math.cos(b)*Math.sin(l),r*Math.sin(b)]};return{S:f(s.lam,0,s.R*AU/RE_EQ),M:f(m.lam,m.bet,m.km/RE_EQ)}}
const vsub=(a,b)=>[a[0]-b[0],a[1]-b[1],a[2]-b[2]],vdot=(a,b)=>a[0]*b[0]+a[1]*b[1]+a[2]*b[2],vlen=a=>Math.hypot(a[0],a[1],a[2]);
function axisDist(ms,solar){const{S,M}=eclVec(ms);if(solar){const u=vsub(M,S),L=vlen(u),k=vdot(M,u)/L;return Math.sqrt(Math.max(0,vdot(M,M)-k*k))}const w=S.map(x=>-x/vlen(S)),k=vdot(M,w);return Math.sqrt(Math.max(0,vdot(M,M)-k*k))}
function goldenMin(f,a,b){const g=(Math.sqrt(5)-1)/2;let c=b-g*(b-a),d=a+g*(b-a),fc=f(c),fd=f(d);for(let i=0;i<40;i++){if(fc<fd){b=d;d=c;fd=fc;c=b-g*(b-a);fc=f(c)}else{a=c;c=d;fc=fd;d=a+g*(b-a);fd=f(d)}}return(a+b)/2}
function syzygy(ms,target,dir){const f=x=>n180(n360(moonEcl(x).lam-sunEcl(x).lam)-target);let t0=ms,f0=f(t0);const st=dir*6*36e5;
 for(let i=0;i<130;i++){const t1=t0+st,f1=f(t1);if(dir>0?(f0<0&&f1>=0&&f1-f0<90):(f0>=0&&f1<0&&f0-f1<90))return bisect(f,Math.min(t0,t1),Math.max(t0,t1));t0=t1;f0=f1}return null}
function classify(tm,solar){const d=axisDist(tm,solar),{S,M}=eclVec(tm),dS=vlen(S),dM=vlen(M);
 if(solar){const pen=RM_RE+dM*(RSUN*6371/RE_EQ+RM_RE)/dS;if(d>1+pen)return null;if(d<1){const u=vsub(M,S),L=vlen(u),along=vdot(M,u)/L*-1,toSurf=Math.abs(along)-Math.sqrt(1-d*d),Lm=RM_RE*vlen(vsub(S,M))/(RSUN*6371/RE_EQ-RM_RE);return{kind:Lm>toSurf?'eTotal':'eAnnular',g:d}}return{kind:'ePartial',g:d}}
 const Rs=RSUN*6371/RE_EQ,ru=1.02*(1-dM*(Rs-1)/dS),rp=1.02*(1+dM*(Rs+1)/dS);if(d-RM_RE>=rp)return null;const mag=(ru-(d-RM_RE))/(2*RM_RE);
 return{kind:d+RM_RE<=ru?'eTotal':d-RM_RE<ru?'ePartial':'ePenumbral',g:d,mag}}
function findEclipse(ms,solar,dir){let t=ms;for(let n=0;n<40;n++){const sz=syzygy(t+dir*36e5,solar?0:180,dir);if(sz==null)return null;const tm=goldenMin(x=>axisDist(x,solar),sz-6*36e5,sz+6*36e5),c=classify(tm,solar);if(c)return{ms:tm,...c,solar};t=sz+dir*2*864e5}return null}

function ecl2v(lam,bet,r,v){const l=lam*D2R,b=bet*D2R;return v.set(r*Math.cos(b)*Math.cos(l),r*Math.sin(b),-r*Math.cos(b)*Math.sin(l))}
function toEq(lam,bet,eps){const l=lam*D2R,b=bet*D2R,e=eps*D2R,x=Math.cos(b)*Math.cos(l),y=Math.cos(b)*Math.sin(l),z=Math.sin(b);
 return{ra:n360(Math.atan2(y*Math.cos(e)-z*Math.sin(e),x)*R2D),dec:Math.asin(clamp(y*Math.sin(e)+z*Math.cos(e),-1,1))*R2D}}
function altAz(ra,dec,lat,lon,ms){const H=(gmst(ms)+lon-ra)*D2R,p=lat*D2R,d=dec*D2R;
 const alt=Math.asin(clamp(Math.sin(p)*Math.sin(d)+Math.cos(p)*Math.cos(d)*Math.cos(H),-1,1));
 const az=Math.atan2(-Math.sin(H),Math.tan(d)*Math.cos(p)-Math.sin(p)*Math.cos(H));return{alt:alt*R2D,az:n360(az*R2D)}}
function sunAlt(ms,lat,lon){const s=sunEcl(ms),q=toEq(s.lam,0,s.eps);return altAz(q.ra,q.dec,lat,lon,ms)}
function moonState(ms){const s=sunEcl(ms),mm=moonEcl(ms);let m=mm;
 if(S.manual){const lam=n360(s.lam+S.elong);m={lam,bet:5.145*Math.sin((lam-mm.node)*D2R),km:384400,node:mm.node}}
 if(!S.incl)m={...m,bet:0};return m}
const elongAt=ms=>n360(moonEcl(ms).lam-sunEcl(ms).lam);
function bisect(f,a,b){let fa=f(a);for(let i=0;i<32;i++){const c=(a+b)/2,fc=f(c);if((fc<0)===(fa<0)){a=c;fa=fc}else b=c}return(a+b)/2}
function nextPhases(ms){const out=[];for(const tg of[0,90,180,270]){const f=x=>n180(elongAt(x)-tg);let t0=ms,f0=f(t0);
 for(let i=0;i<130;i++){const t1=t0+6*36e5,f1=f(t1);if(f0<0&&f1>=0&&f1-f0<90){out.push({k:tg,ms:bisect(f,t0,t1)});break}t0=t1;f0=f1}}return out.sort((a,b)=>a.ms-b.ms)}
function riseSet(ms,lat,lon){const f=x=>sunAlt(x,lat,lon).alt+.833;const r={};let t0=ms,a0=f(t0);
 for(let i=0;i<288;i++){const t1=t0+6e5,a1=f(t1);if(!r.rise&&a0<0&&a1>=0)r.rise=bisect(f,t0,t1);if(!r.set&&a0>=0&&a1<0)r.set=bisect(f,t0,t1);if(r.rise&&r.set)break;t0=t1;a0=a1}return r}
function dayInfo(lat,decl){const p=lat*D2R,d=decl*D2R,c=(Math.sin(-.833*D2R)-Math.sin(p)*Math.sin(d))/(Math.cos(p)*Math.cos(d)+1e-12);
 if(c<=-1)return{len:24,pd:1};if(c>=1)return{len:0,pn:1};return{len:2*Math.acos(c)*R2D/15}}
const declAt=ms=>{const s=sunEcl(ms);return Math.asin(Math.sin(s.eps*D2R)*Math.sin(s.lam*D2R))*R2D};
const gcDist=(a1,o1,a2,o2)=>{const p1=a1*D2R,p2=a2*D2R,dl=(o2-o1)*D2R;return RE*Math.acos(clamp(Math.sin(p1)*Math.sin(p2)+Math.cos(p1)*Math.cos(p2)*Math.cos(dl),-1,1))};
const flatDist=(a1,o1,a2,o2)=>{const k=40007.86/360,r1=(90-a1)*k,r2=(90-a2)*k,dl=(o2-o1)*D2R;return Math.sqrt(r1*r1+r2*r2-2*r1*r2*Math.cos(dl))};

// planets: key, [a,e,I,L,peri,node], rates/century, radius km, tilt, rot h, g
const PL=[
 ['mercury',[.38709927,.20563593,7.00497902,252.2503235,77.45779628,48.33076593],[.00000037,.00001906,-.00594749,149472.67411175,.16047689,-.12534081],2439.7,.03,1407.6,3.7],
 ['venus',[.72333566,.00677672,3.39467605,181.9790995,131.60246718,76.67984255],[.0000039,-.00004107,-.0007889,58517.81538729,.00268329,-.27769418],6051.8,177.4,-5832.5,8.87],
 ['earth',[1.00000261,.01671123,-.00001531,100.46457166,102.93768193,0],[.00000562,-.00004392,-.01294668,35999.37244981,.32327364,0],6371,23.44,23.934,9.81],
 ['mars',[1.52371034,.0933941,1.84969142,-4.55343205,-23.94362959,49.55953891],[.00001847,.00007882,-.00813131,19140.30268499,.44441088,-.29257343],3389.5,25.19,24.62,3.71],
 ['jupiter',[5.202887,.04838624,1.30439695,34.39644051,14.72847983,100.47390909],[-.00011607,-.00013253,-.00183714,3034.74612775,.21252668,.20469106],69911,3.13,9.93,24.79],
 ['saturn',[9.53667594,.05386179,2.48599187,49.95424423,92.59887831,113.66242448],[-.0012506,-.00050991,.00193609,1222.49362201,-.41897216,-.28867794],58232,26.73,10.66,10.44],
 ['uranus',[19.18916464,.04725744,.77263783,313.23810451,170.9542763,74.01692503],[-.00196176,-.00004397,-.00242939,428.48202785,.40805281,.04240589],25362,97.77,-17.24,8.69],
 ['neptune',[30.06992276,.00859048,1.77004347,-55.12002969,44.96476227,131.78422574],[.00026291,.00005105,.00035372,218.45945325,-.32241464,-.00508664],24622,28.32,16.11,11.15]
].map(a=>({k:a[0],el:a[1],rt:a[2],rkm:a[3],tilt:a[4],rot:a[5],g:a[6]}));
PL.push({k:'pluto',el:[39.48211675,.2488273,17.14001206,238.92903833,224.06891629,110.30393684],rt:[-.00031596,.0000517,.00004818,145.20780515,-.04062942,-.01183482],rkm:1188.3,tilt:122.5,rot:-153.3,g:.62,dwarf:1});
function elems(p,ms){const T=dJ(ms)/36525,e=p.el,r=p.rt;return{a:e[0]+r[0]*T,e:e[1]+r[1]*T,I:(e[2]+r[2]*T)*D2R,L:e[3]+r[3]*T,wp:e[4]+r[4]*T,Om:e[5]+r[5]*T}}
function kep(q,E){const xp=q.a*(Math.cos(E)-q.e),yp=q.a*Math.sqrt(1-q.e*q.e)*Math.sin(E),w=(q.wp-q.Om)*D2R,O=q.Om*D2R,cw=Math.cos(w),sw=Math.sin(w),cO=Math.cos(O),sO=Math.sin(O),cI=Math.cos(q.I),sI=Math.sin(q.I);
 return[(cw*cO-sw*sO*cI)*xp+(-sw*cO-cw*sO*cI)*yp,(cw*sO+sw*cO*cI)*xp+(-sw*sO+cw*cO*cI)*yp,sw*sI*xp+cw*sI*yp]}
function helio(p,ms){const q=elems(p,ms),M=n180(q.L-q.wp)*D2R;let E=M+q.e*Math.sin(M);for(let i=0;i<7;i++)E-=(E-q.e*Math.sin(E)-M)/(1-q.e*Math.cos(E));return kep(q,E)}

// ================= state =================
const SPEEDS=[1,10,60,600,3600,21600,86400,604800,2629800,31557600];
const SPU=[[1,'uS'],[10,'uS'],[1,'uMin'],[10,'uMin'],[1,'uH'],[6,'uH'],[1,'uD'],[1,'uW'],[1,'uMo'],[1,'uY']];
const S={tz:'dev',hm:2,view:'earth',ms:Date.now(),sk:10,playing:true,manual:false,elong:90,incl:true,place:'waw',lat:52.23,lon:21.01,az:200,alt:6,h:.0004,seaLat:52.2,v0:7.85,mass:70,focus:'earth',
 fx:{orbits:1,labels:1,atmo:1,clouds:1,stars:1,grid:0,axis:1,cones:0,rays:0,sats:0,cities:1,grav:0,realMoon:1,realScale:0,dwarf:1,moons:1,belt:1,hz:0,geo:0,skyPl:1,skylines:0,dso:1,radec:0,altaz:0,sunArc:0}};
const speed=()=>S.sk<10?-SPEEDS[9-S.sk]:SPEEDS[S.sk-10];
const CITIES=[
 ['waw',52.23,21.01,'Warszawa|Warsaw|Warschau|Varsovia|Varsovie|Варшава'],['krk',50.06,19.94,'Kraków|Kraków|Krakau|Cracovia|Cracovie|Краків'],['lon',51.51,-.13,'Londyn|London|London|Londres|Londres|Лондон'],
 ['par',48.86,2.35,'Paryż|Paris|Paris|París|Paris|Париж'],['ber',52.52,13.4,'Berlin|Berlin|Berlin|Berlín|Berlin|Берлін'],['mad',40.42,-3.7,'Madryt|Madrid|Madrid|Madrid|Madrid|Мадрид'],
 ['kyi',50.45,30.52,'Kijów|Kyiv|Kyjiw|Kiev|Kyiv|Київ'],['rek',64.15,-21.94,'Reykjavík|Reykjavík|Reykjavík|Reikiavik|Reykjavik|Рейк\'явік'],['tro',69.65,18.96,'Tromsø|Tromsø|Tromsø|Tromsø|Tromsø|Тромсе'],
 ['cai',30.04,31.24,'Kair|Cairo|Kairo|El Cairo|Le Caire|Каїр'],['nyc',40.71,-74.01,'Nowy Jork|New York|New York|Nueva York|New York|Нью-Йорк'],['qui',-.18,-78.47,'Quito|Quito|Quito|Quito|Quito|Кіто'],
 ['rio',-22.91,-43.17,'Rio de Janeiro|Rio de Janeiro|Rio de Janeiro|Río de Janeiro|Rio de Janeiro|Ріо-де-Жанейро'],['scl',-33.45,-70.67,'Santiago|Santiago|Santiago|Santiago|Santiago|Сантьяго'],
 ['cpt',-33.92,18.42,'Kapsztad|Cape Town|Kapstadt|Ciudad del Cabo|Le Cap|Кейптаун'],['sin',1.35,103.82,'Singapur|Singapore|Singapur|Singapur|Singapour|Сінгапур'],
 ['tok',35.68,139.69,'Tokio|Tokyo|Tokio|Tokio|Tokyo|Токіо'],['syd',-33.87,151.21,'Sydney|Sydney|Sydney|Sídney|Sydney|Сідней'],['mcm',-77.85,166.67,'McMurdo (Antarktyda)|McMurdo (Antarctica)|McMurdo (Antarktis)|McMurdo (Antártida)|McMurdo (Antarctique)|Мак-Мердо (Антарктида)'],
 ['gda',54.35,18.65,'Gdańsk'],['wro',51.11,17.04,'Wrocław|Wrocław|Breslau|Breslavia|Wrocław|Вроцлав'],['poz',52.41,16.93,'Poznań|Poznań|Posen|Poznań|Poznań|Познань'],['lod',51.76,19.46,'Łódź|Łódź|Lodz|Łódź|Łódź|Лодзь'],
 ['rom',41.9,12.5,'Rzym|Rome|Rom|Roma|Rome|Рим'],['vie',48.21,16.37,'Wiedeń|Vienna|Wien|Viena|Vienne|Відень'],['pra',50.08,14.44,'Praga|Prague|Prag|Praga|Prague|Прага'],['bud',47.5,19.04,'Budapeszt|Budapest|Budapest|Budapest|Budapest|Будапешт'],
 ['ams',52.37,4.9,'Amsterdam|Amsterdam|Amsterdam|Ámsterdam|Amsterdam|Амстердам'],['sto',59.33,18.07,'Sztokholm|Stockholm|Stockholm|Estocolmo|Stockholm|Стокгольм'],['osl',59.91,10.75,'Oslo|Oslo|Oslo|Oslo|Oslo|Осло'],['hel',60.17,24.94,'Helsinki|Helsinki|Helsinki|Helsinki|Helsinki|Гельсінкі'],
 ['lis',38.72,-9.14,'Lizbona|Lisbon|Lissabon|Lisboa|Lisbonne|Лісабон'],['bcn',41.39,2.17,'Barcelona|Barcelona|Barcelona|Barcelona|Barcelone|Барселона'],['ath',37.98,23.73,'Ateny|Athens|Athen|Atenas|Athènes|Афіни'],['ist',41.01,28.98,'Stambuł|Istanbul|Istanbul|Estambul|Istanbul|Стамбул'],
 ['mos',55.76,37.62,'Moskwa|Moscow|Moskau|Moscú|Moscou|Москва'],['lvi',49.84,24.03,'Lwów|Lviv|Lwiw|Leópolis|Lviv|Львів'],['vil',54.69,25.28,'Wilno|Vilnius|Vilnius|Vilna|Vilnius|Вільнюс'],['dub',53.35,-6.26,'Dublin|Dublin|Dublin|Dublín|Dublin|Дублін'],
 ['tlv',32.09,34.78,'Tel Awiw|Tel Aviv|Tel Aviv|Tel Aviv|Tel Aviv|Тель-Авів'],['dxb',25.2,55.27,'Dubaj|Dubai|Dubai|Dubái|Dubaï|Дубай'],['ryd',24.71,46.68,'Rijad|Riyadh|Riad|Riad|Riyad|Ер-Ріяд'],['thr',35.69,51.39,'Teheran|Tehran|Teheran|Teherán|Téhéran|Тегеран'],
 ['del',28.61,77.21,'Delhi|Delhi|Delhi|Delhi|Delhi|Делі'],['bom',19.08,72.88,'Mumbaj|Mumbai|Mumbai|Bombay|Bombay|Мумбаї'],['kar',24.86,67.01,'Karaczi|Karachi|Karatschi|Karachi|Karachi|Карачі'],['dac',23.81,90.41,'Dhaka|Dhaka|Dhaka|Daca|Dacca|Дакка'],
 ['bkk',13.76,100.5,'Bangkok|Bangkok|Bangkok|Bangkok|Bangkok|Бангкок'],['jkt',-6.21,106.85,'Dżakarta|Jakarta|Jakarta|Yakarta|Jakarta|Джакарта'],['mnl',14.6,120.98,'Manila|Manila|Manila|Manila|Manille|Маніла'],['hkg',22.32,114.17,'Hongkong|Hong Kong|Hongkong|Hong Kong|Hong Kong|Гонконг'],
 ['pek',39.9,116.41,'Pekin|Beijing|Peking|Pekín|Pékin|Пекін'],['sha',31.23,121.47,'Szanghaj|Shanghai|Shanghai|Shanghái|Shanghai|Шанхай'],['sel',37.57,126.98,'Seul|Seoul|Seoul|Seúl|Séoul|Сеул'],['osa',34.69,135.5,'Osaka|Osaka|Osaka|Osaka|Osaka|Осака'],
 ['mel',-37.81,144.96,'Melbourne|Melbourne|Melbourne|Melbourne|Melbourne|Мельбурн'],['per',-31.95,115.86,'Perth|Perth|Perth|Perth|Perth|Перт'],['akl',-36.85,174.76,'Auckland|Auckland|Auckland|Auckland|Auckland|Окленд'],['hnl',21.31,-157.86,'Honolulu|Honolulu|Honolulu|Honolulu|Honolulu|Гонолулу'],
 ['anc',61.22,-149.9,'Anchorage|Anchorage|Anchorage|Anchorage|Anchorage|Анкоридж'],['lax',34.05,-118.24,'Los Angeles|Los Angeles|Los Angeles|Los Ángeles|Los Angeles|Лос-Анджелес'],['sfo',37.77,-122.42,'San Francisco|San Francisco|San Francisco|San Francisco|San Francisco|Сан-Франциско'],['yvr',49.28,-123.12,'Vancouver|Vancouver|Vancouver|Vancouver|Vancouver|Ванкувер'],
 ['chi',41.88,-87.63,'Chicago|Chicago|Chicago|Chicago|Chicago|Чикаго'],['hou',29.76,-95.37,'Houston|Houston|Houston|Houston|Houston|Х\'юстон'],['mia',25.76,-80.19,'Miami|Miami|Miami|Miami|Miami|Маямі'],['tor',43.65,-79.38,'Toronto|Toronto|Toronto|Toronto|Toronto|Торонто'],
 ['mex',19.43,-99.13,'Meksyk (miasto)|Mexico City|Mexiko-Stadt|Ciudad de México|Mexico|Мехіко'],['bog',4.71,-74.07,'Bogota|Bogotá|Bogotá|Bogotá|Bogota|Богота'],['lim',-12.05,-77.04,'Lima|Lima|Lima|Lima|Lima|Ліма'],['sao',-23.55,-46.63,'São Paulo|São Paulo|São Paulo|São Paulo|São Paulo|Сан-Паулу'],
 ['bue',-34.6,-58.38,'Buenos Aires|Buenos Aires|Buenos Aires|Buenos Aires|Buenos Aires|Буенос-Айрес'],['ush',-54.8,-68.3,'Ushuaia|Ushuaia|Ushuaia|Ushuaia|Ushuaïa|Ушуая'],['los',6.52,3.38,'Lagos|Lagos|Lagos|Lagos|Lagos|Лагос'],['nbo',-1.29,36.82,'Nairobi|Nairobi|Nairobi|Nairobi|Nairobi|Найробі'],
 ['add',9.03,38.74,'Addis Abeba|Addis Ababa|Addis Abeba|Adís Abeba|Addis-Abeba|Аддис-Абеба'],['kin',-4.44,15.27,'Kinszasa|Kinshasa|Kinshasa|Kinsasa|Kinshasa|Кіншаса'],['jnb',-26.2,28.05,'Johannesburg|Johannesburg|Johannesburg|Johannesburgo|Johannesburg|Йоганнесбург'],['cas',33.57,-7.59,'Casablanca|Casablanca|Casablanca|Casablanca|Casablanca|Касабланка'],
 ['nuk',64.18,-51.72,'Nuuk|Nuuk|Nuuk|Nuuk|Nuuk|Нуук'],['lyr',78.22,15.65,'Longyearbyen (Svalbard)|Longyearbyen (Svalbard)|Longyearbyen (Spitzbergen)|Longyearbyen (Svalbard)|Longyearbyen (Svalbard)|Лонгйір (Шпіцберген)'],['nor',69.35,88.2,'Norylsk|Norilsk|Norilsk|Norilsk|Norilsk|Норильськ'],['nov',55.03,82.92,'Nowosybirsk|Novosibirsk|Nowosibirsk|Novosibirsk|Novossibirsk|Новосибірськ'],
].map(a=>({id:a[0],lat:a[1],lon:a[2],n:a[3]}));
const city=id=>CITIES.find(c=>c.id===id);
const placeName=()=>S.place==='custom'?t('myPlace'):pick(city(S.place).n);
const ECL=[
 ['s',Date.UTC(1999,7,11,11,3),'eTotal','Europa, Bliski Wschód|Europe, Middle East|Europa, Naher Osten|Europa, Oriente Medio|Europe, Moyen-Orient|Європа, Близький Схід'],
 ['s',Date.UTC(2024,3,8,18,17),'eTotal','Meksyk, USA, Kanada|Mexico, USA, Canada|Mexiko, USA, Kanada|México, EE. UU., Canadá|Mexique, États-Unis, Canada|Мексика, США, Канада'],
 ['s',Date.UTC(2026,7,12,17,46),'eTotal','Grenlandia, Islandia, Hiszpania|Greenland, Iceland, Spain|Grönland, Island, Spanien|Groenlandia, Islandia, España|Groenland, Islande, Espagne|Гренландія, Ісландія, Іспанія'],
 ['s',Date.UTC(2027,1,6,16,0),'eAnnular','Chile, Argentyna, Atlantyk|Chile, Argentina, Atlantic|Chile, Argentinien, Atlantik|Chile, Argentina, Atlántico|Chili, Argentine, Atlantique|Чилі, Аргентина, Атлантика'],
 ['s',Date.UTC(2027,7,2,10,7),'eTotal','Hiszpania, Maroko, Egipt|Spain, Morocco, Egypt|Spanien, Marokko, Ägypten|España, Marruecos, Egipto|Espagne, Maroc, Égypte|Іспанія, Марокко, Єгипет'],
 ['s',Date.UTC(2028,6,22,2,56),'eTotal','Australia, Nowa Zelandia|Australia, New Zealand|Australien, Neuseeland|Australia, Nueva Zelanda|Australie, Nouvelle-Zélande|Австралія, Нова Зеландія'],
 ['l',Date.UTC(2025,2,14,6,59),'eTotal',''],['l',Date.UTC(2025,8,7,18,12),'eTotal',''],['l',Date.UTC(2026,2,3,11,34),'eTotal',''],['l',Date.UTC(2026,7,28,4,13),'ePartial',''],['l',Date.UTC(2028,11,31,16,52),'eTotal','']
];
const SATS=[{id:'iss',n:'ISS',alt:420,inc:51.64,raan:40,ph:0,g:'leo'},{id:'tgo',n:'Tiangong',alt:385,inc:41.5,raan:200,ph:1.3,g:'leo'},{id:'hst',n:'Hubble',alt:535,inc:28.47,raan:130,ph:2,g:'leo'},{id:'stl',n:'Starlink',alt:550,inc:53,raan:250,ph:4,g:'leo'},
 {id:'sso',n:'Sentinel-2',alt:786,inc:98.6,raan:300,ph:1,g:'leo'},{id:'lsat',n:'Landsat 9',alt:705,inc:98.2,raan:320,ph:3.5,g:'leo'},{id:'irid',n:'Iridium',alt:780,inc:86.4,raan:15,ph:5,g:'leo'},{id:'ow',n:'OneWeb',alt:1200,inc:87.9,raan:95,ph:2.6,g:'leo'},
 {id:'noaa',n:'NOAA-20',alt:825,inc:98.7,raan:340,ph:.7,g:'wx'},{id:'mtg',n:'Meteosat',alt:35786,inc:0,raan:0,ph:0,geo:1,lon:0,g:'wx'},{id:'goese',n:'GOES-East',alt:35786,inc:0,raan:0,ph:0,geo:1,lon:-75.2,g:'wx'},{id:'goesw',n:'GOES-West',alt:35786,inc:0,raan:0,ph:0,geo:1,lon:-137,g:'wx'},{id:'him',n:'Himawari-9',alt:35786,inc:0,raan:0,ph:0,geo:1,lon:140.7,g:'wx'},
 ...[['Astra 1 (19,2°E)',19.2],['Hot Bird (13°E)',13],['Eutelsat 7 (7°E)',7],['Astra 2 (28,2°E)',28.2],['Astra 3 (23,5°E)',23.5],['Thor (0,8°W)',-.8],['Nilesat (7°W)',-7],['Hispasat (30°W)',-30],['Intelsat 901 (27,5°W)',-27.5],['Türksat (42°E)',42],['Badr (26°E)',26],['AsiaSat 5 (100,5°E)',100.5],['DirecTV (101°W)',-101],['EchoStar (110°W)',-110],['Amazonas (61°W)',-61]].map(([n,l],i)=>({id:'tv'+i,n,alt:35786,inc:0,raan:0,ph:0,geo:1,lon:l,g:'tv',lbl:i<6||l<-60||l>90})),
 ...[6,5,5,5,5,5].flatMap((n,pl)=>Array.from({length:n},(_,k)=>[pl,k,n])).map(([pl,k,n],i)=>{return{id:'gps'+i,n:'GPS '+'ABCDEF'[pl]+(k+1),alt:20180,inc:55,raan:pl*60+10,ph:k*TAU/n+pl*.55,g:'gps',lbl:k===0,line:k===0}}),
 ...Array.from({length:27},(_,i)=>{const pl=i%3,k=Math.floor(i/3);return{id:'gal'+i,n:'Galileo '+'ABC'[pl]+(k+1),alt:23222,inc:56,raan:pl*120+40,ph:k*TAU/9+pl*TAU/27,g:'gal',lbl:k===0,line:k===0}})]
.map(s=>{const a=RE+s.alt;s.P=TAU*Math.sqrt(a*a*a/MU);s.v=Math.sqrt(MU/a);return s});

// ================= renderer & scenes =================
const stage=$('#stage'),cv=$('#gl');
let R;try{R=new THREE.WebGLRenderer({canvas:cv,antialias:true})}catch(e){$('#loading').textContent='WebGL?';throw e}
R.setPixelRatio(Math.min(window.devicePixelRatio||1,2));
const SA=new THREE.Scene(),SB=new THREE.Scene();
const camA=new THREE.PerspectiveCamera(50,1,.005,4e5),camB=new THREE.PerspectiveCamera(45,1,.003,4e4),camO=new THREE.PerspectiveCamera(60,1,2e-5,4e4);
const ctlA=new THREE.OrbitControls(camA,cv),ctlB=new THREE.OrbitControls(camB,cv);
for(const c of[ctlA,ctlB]){c.enableDamping=true;c.dampingFactor=.08;c.rotateSpeed=.6;c.enabled=false}
ctlB.minDistance=1.08;ctlB.maxDistance=900;ctlA.minDistance=.02;ctlA.maxDistance=1.2e5;
const V=()=>new THREE.Vector3();
function ll2v(lat,lon,r,v){const a=lat*D2R,b=lon*D2R;return v.set(r*Math.cos(a)*Math.cos(b),r*Math.sin(a),-r*Math.cos(a)*Math.sin(b))}

// ---------- textures ----------
const BIG=(()=>{try{return!/Mobi|Android|iPhone|iPad/i.test(navigator.userAgent)&&Math.max(screen.width,screen.height)*(window.devicePixelRatio||1)>=1800}catch(e){return false}})();
const ETW=BIG?4096:2048,ETH=ETW/2,eCv=cnv(ETW,ETH),eTex=new THREE.CanvasTexture(eCv);eTex.anisotropy=8;
const LTW=2048,LTH=1024,lCv=cnv(LTW,LTH),lTex=new THREE.CanvasTexture(lCv);
const RANGES=[[31,85,5,14,1],[37,71,3,6,.9],[43,82,3,10,.8],[-10,-76,8,2.5,.9],[-25,-68,8,2.5,1],[-40,-71,8,2,.7],[5,-74,5,2.5,.7],[47,-114,9,6,.7],[38,-107,5,5,.7],[46.5,10,1.5,4,.8],[42.5,44,1.2,4,.7],[32,50,4,4,.6],[9,39,4,3,.55],[32,-5,2,6,.5],[64,14,5,4,.4],[58,59.5,8,3,.25],
 [38,-80,5,3,.3],[-27,150,10,2,.3],[22,-103,6,3,.5],[47.5,24,2,4,.35],[39,36,2,8,.5],[-29,29,3,2,.4],[36,138,3,2,.4],[61,-148,4,10,.6],[52,98,4,8,.45],[63,140,6,14,.35],[-43,171,3,2,.5],[72,-40,8,18,.5],[-80,30,8,120,.5]];
function mtnH(lat,lon){let s=0;for(const r of RANGES){let dl=lon-r[1];dl-=360*Math.round(dl/360);const q=((lat-r[0])/r[2])**2+(dl/r[3])**2;if(q<9)s+=r[4]*Math.exp(-q)}return Math.min(1,s)}
const LIGHTS=[[35.7,139.7,3],[28.6,77.2,3],[31.2,121.5,3],[-23.5,-46.6,3],[19.4,-99.1,3],[30,31.2,3],[19.1,72.9,3],[39.9,116.4,3],[23.8,90.4,2.5],[34.7,135.5,2.5],[40.7,-74,3],[24.9,67,2.5],[-34.6,-58.4,2.5],[29.6,106.5,2],[41,29,2.5],[22.6,88.4,2.5],[14.6,121,2.5],[6.5,3.4,2.5],[-22.9,-43.2,2.5],[39.1,117.2,2],
[-4.3,15.3,2],[23.1,113.3,3],[34.05,-118.25,3],[55.76,37.62,3],[22.5,114.1,2.5],[31.5,74.3,2],[12.97,77.6,2],[48.86,2.35,3],[4.7,-74.1,2],[-6.2,106.8,3],[13.1,80.3,2],[-12.05,-77.04,2],[13.75,100.5,2.5],[37.57,126.98,3],[35.2,136.9,2],[17.4,78.5,2],[51.5,-.13,3],[35.7,51.4,2.5],[41.88,-87.63,3],[30.66,104.06,2],
[32.06,118.8,2],[30.6,114.3,2],[10.8,106.7,2],[-8.84,13.23,1.5],[23,72.6,2],[3.14,101.7,2],[34.3,108.9,2],[22.3,114.2,2.5],[30.27,120.15,2],[41.8,123.4,2],[24.7,46.7,2],[33.3,44.4,2],[-33.45,-70.67,2],[21.2,72.8,1.5],[40.42,-3.7,2.5],[31.3,120.6,1.5],[18.5,73.9,1.5],[45.75,126.65,1.5],[29.76,-95.37,2.5],[32.78,-96.8,2.5],
[43.65,-79.38,2.5],[-6.8,39.28,1.5],[25.76,-80.19,2.5],[-19.9,-43.94,2],[1.35,103.82,2],[39.95,-75.17,2],[33.75,-84.39,2],[33.6,130.4,1.5],[15.5,32.56,1.5],[41.39,2.17,2],[-26.2,28.05,2.5],[59.93,30.36,2],[36.07,120.38,1.5],[38.91,121.6,1.5],[38.9,-77.04,2.5],[16.8,96.15,1.5],[31.2,29.92,1.5],[36.65,117,1.5],[20.67,-103.35,1.5],[39.93,32.86,1.5],
[22.36,91.8,1.5],[-37.81,144.96,2],[-33.87,151.21,2.5],[5.36,-4,1.5],[25.67,-100.31,1.5],[42.36,-71.06,2],[33.45,-112.07,2],[42.33,-83.05,2],[45.5,-73.57,2],[52.52,13.4,2.5],[41.9,12.5,2],[45.46,9.19,2.5],[52.23,21.01,2],[50.45,30.52,2],[48.2,16.37,1.5],[47.5,19.04,1.5],[50.08,14.43,1.5],[52.37,4.9,2],[50.85,4.35,2],[51.45,7.01,2.5],
[53.55,10,1.5],[48.14,11.58,1.5],[50.11,8.68,1.5],[38.72,-9.14,1.5],[37.98,23.73,1.5],[44.43,26.1,1.5],[59.33,18.07,1.2],[60.17,24.94,1],[59.91,10.75,1],[55.68,12.57,1.2],[53.35,-6.26,1.2],[53.48,-2.24,1.8],[52.49,-1.89,1.5],[55.86,-4.25,1.2],[50.06,19.94,1.3],[50.26,19.02,1.5],[53.9,27.57,1.3],[33.57,-7.59,1.5],[36.75,3.06,1.5],[36.8,10.18,1.2],
[-1.29,36.82,1.5],[9.03,38.74,1.5],[5.6,-.19,1.5],[14.69,-17.45,1.2],[-33.92,18.42,1.5],[-29.86,31.02,1.2],[41.3,69.24,1.5],[43.24,76.89,1.2],[34.53,69.17,1.2],[21.49,39.19,1.5],[25.2,55.27,2],[25.29,51.53,1.2],[29.37,47.98,1.2],[32.08,34.78,1.5],[33.89,35.5,1.2],[36.3,59.6,1.2],[6.93,79.86,1.2],[27.7,85.3,1],[21.03,105.85,1.5],[25.03,121.56,2],
[35.18,129.08,1.5],[43.06,141.35,1.2],[-31.95,115.86,1.2],[-27.47,153.03,1.5],[-34.93,138.6,1.2],[-36.85,174.76,1.2],[49.28,-123.12,1.8],[47.6,-122.33,2],[37.77,-122.42,2.5],[32.72,-117.16,1.8],[36.17,-115.14,1.5],[39.74,-104.99,1.8],[44.98,-93.27,1.8],[38.63,-90.2,1.5],[29.95,-90.07,1.2],[28.54,-81.38,1.5],[27.95,-82.46,1.5],[35.23,-80.84,1.5],[39.1,-94.58,1.5],[23.11,-82.37,1.2],
[18.49,-69.93,1.2],[10.48,-66.9,1.5],[6.24,-75.58,1.2],[-.18,-78.47,1.2],[-2.17,-79.92,1.2],[-16.5,-68.15,1],[-15.79,-47.88,1.5],[-12.97,-38.5,1.5],[-8.05,-34.9,1.5],[-3.73,-38.53,1.5],[-30.03,-51.23,1.5],[-25.43,-49.27,1.5],[-34.9,-56.16,1.2],[-31.42,-64.18,1.2],[55.03,82.92,1.3],[56.84,60.6,1.3],[55.8,49.1,1.2],[53.2,50.15,1],[47.23,39.7,1.2],[48.7,44.5,1],
[54.98,73.37,1],[56.01,92.85,1],[52.29,104.3,1],[43.12,131.9,1],[47.89,106.9,1],[43.83,87.62,1.2],[36.06,103.83,1.2],[25.04,102.71,1.5],[34.75,113.65,2],[28.23,112.94,1.5],[26.07,119.3,1.5],[24.48,118.09,1.5],[22.82,108.32,1.2],[37.87,112.55,1.2],[38.04,114.51,1.5],[31.82,117.23,1.5],[-7.25,112.75,1.5],[-6.9,107.6,1.5],[3.6,98.67,1.2],[10.3,123.9,1],
[11.56,104.92,1],[25.6,85.1,1.2],[26.85,80.95,1.5],[26.9,75.8,1.5],[26.45,80.33,1.2],[21.15,79.09,1.2],[33.68,73.05,1.2],[31.42,73.08,1.2],[21.3,-157.85,1],[61.22,-149.9,.8],[64.15,-21.94,.8],[-17.83,31.05,1],[-15.42,28.28,1],[12,8.52,1.5],[9.06,7.49,1.2],[4.05,9.7,1.2],[-18.9,47.52,1],[2.04,45.34,1],[15.35,44.2,1],[23.59,58.4,1]];
function decodeWorld(j){const sc=j.UTF8Scale||1024,out=[];
 const dec=(s,o)=>{if(typeof s!=='string')return s;const r=[];let px=o?o[0]:0,py=o?o[1]:0;for(let i=0;i<s.length;i+=2){let x=s.charCodeAt(i)-64,y=s.charCodeAt(i+1)-64;x=(x>>1)^(-(x&1));y=(y>>1)^(-(y&1));x+=px;y+=py;px=x;py=y;r.push([x/sc,y/sc])}return r};
 for(const f of j.features||[]){const g=f.geometry;if(!g)continue;const eo=g.encodeOffsets||f.encodeOffsets||[];let polys=[];
  if(g.type==='Polygon')polys=[g.coordinates.map((r,i)=>dec(r,eo[i]))];
  else if(g.type==='MultiPolygon')polys=g.coordinates.map((p,i)=>p.map((r,k)=>dec(r,eo[i]&&eo[i][k])));
  out.push({name:(f.properties&&f.properties.name)||'',polys})}return out}
function tracePolys(c,f,off,W,H){for(const poly of f.polys)for(const ring of poly){if(!ring||ring.length<3)continue;const pts=[];let prev=null;
 for(const p of ring){let lo=p[0];if(prev!==null){while(lo-prev>180)lo-=360;while(lo-prev<-180)lo+=360}pts.push([lo,p[1]]);prev=lo}
 if(Math.abs(pts[pts.length-1][0]-pts[0][0])>300){const pl=pts.reduce((s,p)=>s+p[1],0)/pts.length>0?90:-90;pts.push([pts[pts.length-1][0],pl],[pts[0][0],pl])}
 pts.forEach((p,i)=>{const x=(p[0]+off+180)/360*W,y=(90-p[1])/180*H;i?c.lineTo(x,y):c.moveTo(x,y)});c.closePath()}}
let oceanCv=null;
function relief(lc,W,H){const RW=2048,RH=1024,m=cnv(RW,RH),mx=m.getContext('2d');mx.drawImage(lc,0,0,RW,RH);const md=mx.getImageData(0,0,RW,RH).data,n1=makeNoise(91,24,12,6),n2=makeNoise(17,64,32,3),Hh=new Float32Array(RW*RH);
 for(let j=0;j<RH;j++){const lat=90-(j+.5)/RH*180;for(let i=0;i<RW;i++){const k=j*RW+i;if(md[k*4+3]<10)continue;const lon=(i+.5)/RW*360-180,u=i/RW,v=j/RH,q=n1(u,v),q2=n2(u,v),rd=1-Math.abs(2*q-1),mt=mtnH(lat,lon);Hh[k]=.05*q2+mt*(.06+.94*Math.pow(rd,3))*(.55+.45*q2)}}
 const out=mx.createImageData(RW,RH),od=out.data,sn=cnv(RW,RH),sx=sn.getContext('2d'),sd=sx.createImageData(RW,RH),sdd=sd.data;
 for(let j=1;j<RH-1;j++)for(let i=0;i<RW;i++){const k=j*RW+i;if(md[k*4+3]<10)continue;const l=Hh[j*RW+(i+RW-1)%RW],r=Hh[j*RW+(i+1)%RW],sh=((l-r)+(Hh[k-RW]-Hh[k+RW]))*10;
  od[k*4]=od[k*4+1]=od[k*4+2]=clamp(128+sh*128,0,255);od[k*4+3]=255;const sw=smooth(.42,.7,Hh[k]);if(sw>0){sdd[k*4]=sdd[k*4+1]=sdd[k*4+2]=246;sdd[k*4+3]=sw*235}}
 mx.putImageData(out,0,0);sx.putImageData(sd,0,0);return{m,sn,md}}
function paintLights(md){const x=lCv.getContext('2d'),W=LTW,H=LTH,r=rng(31);x.globalCompositeOperation='source-over';x.fillStyle='#000';x.fillRect(0,0,W,H);x.globalCompositeOperation='lighter';
 const dot=(lat,lon,rad,a)=>{const cx=(lon+180)/360*W,cy=(90-lat)/180*H,sx=1/Math.max(.3,Math.cos(lat*D2R)),g=x.createRadialGradient(0,0,0,0,0,rad);g.addColorStop(0,`rgba(255,220,160,${a})`);g.addColorStop(.35,`rgba(255,175,85,${a*.45})`);g.addColorStop(1,'rgba(255,140,40,0)');x.save();x.translate(cx,cy);x.scale(sx,1);x.fillStyle=g;x.fillRect(-rad,-rad,2*rad,2*rad);x.restore()};
 const land=(lat,lon)=>{if(!md)return true;const i=((Math.floor((lon+180)/360*2048)%2048)+2048)%2048,j=clamp(Math.floor((90-lat)/180*1024),0,1023);return md[(j*2048+i)*4+3]>10};
 for(const[la,lo,s]of LIGHTS){dot(la,lo,2+s*2.2,.95);if(!md)continue;const n=Math.round(s*s*24);for(let i=0;i<n;i++){const a=r()*TAU,d=Math.pow(r(),.7)*s*1.15,pl=la+Math.sin(a)*d,po=lo+Math.cos(a)*d/Math.max(.3,Math.cos(la*D2R));if(land(pl,po))dot(pl,po,.7+r()*1.5,.22+r()*.45)}}
 x.globalCompositeOperation='source-over';lTex.needsUpdate=true}
function paintEarth(world){const W=ETW,H=ETH,c=eCv.getContext('2d'),S2=W/2048;let g;
 if(oceanCv)c.drawImage(oceanCv,0,0);else{g=c.createLinearGradient(0,0,0,H);[[0,'#2b4d6e'],[.1,'#173f6a'],[.5,'#0a2a55'],[.9,'#173f6a'],[1,'#2b4d6e']].forEach(q=>g.addColorStop(q[0],q[1]));c.fillStyle=g;c.fillRect(0,0,W,H);
  const on=makeNoise(11,8,4,6),nz=paint(1024,512,(u,v,o)=>{const q=on(u,v);o[0]=o[1]=o[2]=q*255});c.save();c.globalAlpha=.3;c.globalCompositeOperation='overlay';c.drawImage(nz,0,0,W,H);c.restore();
  g=c.createLinearGradient(0,0,0,H*.12);g.addColorStop(0,'rgba(235,242,248,.95)');g.addColorStop(1,'rgba(235,242,248,0)');c.fillStyle=g;c.fillRect(0,0,W,H*.12);oceanCv=cnv(W,H);oceanCv.getContext('2d').drawImage(eCv,0,0)}
 if(!world){paintLights(null);eTex.needsUpdate=true;return}const feats=decodeWorld(world),offs=[-360,0,360];
 c.lineJoin='round';for(const[w,a]of[[34,.045],[18,.07],[9,.11],[3.5,.18]]){c.strokeStyle=`rgba(72,165,205,${a})`;c.lineWidth=w*S2;c.beginPath();for(const f of feats)for(const o of offs)tracePolys(c,f,o,W,H);c.stroke()}
 const lc=cnv(W,H),x=lc.getContext('2d');g=x.createLinearGradient(0,0,0,H);
 [[0,'#e4ecf1'],[.08,'#9aa18b'],[.14,'#5a6d43'],[.22,'#4b763a'],[.3,'#87884f'],[.36,'#b39a62'],[.43,'#6c8a3c'],[.5,'#2e6a2b'],[.57,'#5a8838'],[.64,'#a48c5a'],[.72,'#5d8844'],[.8,'#6c7a5a'],[.86,'#d8e2ea'],[1,'#f2f6f9']].forEach(q=>g.addColorStop(q[0],q[1]));
 x.fillStyle=g;x.beginPath();for(const f of feats)for(const o of offs)tracePolys(x,f,o,W,H);x.fill('evenodd');const mask=cnv(W,H);mask.getContext('2d').drawImage(lc,0,0);
 x.globalCompositeOperation='source-atop';
 const blob=(lat,lon,rl,ro,col,a)=>{for(const o of offs){const cx=(lon+o+180)/360*W,cy=(90-lat)/180*H,rx=ro/360*W,ry=rl/180*H;x.save();x.translate(cx,cy);x.scale(rx/ry,1);const rg=x.createRadialGradient(0,0,0,0,0,ry);rg.addColorStop(0,col);rg.addColorStop(1,'rgba(0,0,0,0)');x.globalAlpha=a;x.fillStyle=rg;x.fillRect(-ry,-ry,2*ry,2*ry);x.restore()}};
 [[23,12,10,28],[23,47,8,11],[27,71,4,6],[32,57,5,9],[41,95,5,18],[-25,131,9,15],[-23,20,6,7],[-23,-69,7,3],[34,-113,6,7],[-45,-69,7,4]].forEach(b=>blob(b[0],b[1],b[2],b[3],'rgb(205,172,112)',.85));
 blob(33,88,5,10,'rgb(140,125,100)',.7);[[-4,-62,9,15],[0,22,6,9],[-1,113,6,12],[60,100,8,40],[58,-100,7,30]].forEach(b=>blob(b[0],b[1],b[2],b[3],b[0]>40?'rgb(40,80,45)':'rgb(30,90,35)',.6));
 const r=rng(5);for(let i=0;i<26000*S2*S2;i++){const px=r()*W,py=r()*H,sz=(1+r()*2.5)*S2;x.fillStyle=r()<.5?'rgba(0,0,0,.07)':'rgba(255,255,255,.05)';x.fillRect(px,py,sz,sz)}
 x.globalCompositeOperation='source-over';for(const f of feats)if(/greenland|antarctica/i.test(f.name)){x.fillStyle='#eef3f7';x.beginPath();for(const o of offs)tracePolys(x,f,o,W,H);x.fill('evenodd')}
 const rl=relief(lc,W,H);x.globalCompositeOperation='overlay';x.drawImage(rl.m,0,0,W,H);x.globalCompositeOperation='source-over';x.drawImage(rl.sn,0,0,W,H);x.globalCompositeOperation='destination-in';x.drawImage(mask,0,0);x.globalCompositeOperation='source-over';
 c.drawImage(lc,0,0);c.strokeStyle='rgba(255,255,255,.15)';c.lineWidth=.7*S2;c.beginPath();for(const f of feats)for(const o of offs)tracePolys(c,f,o,W,H);c.stroke();
 paintLights(rl.md);eTex.needsUpdate=true}
paintEarth(null);
const cloudTex=new THREE.CanvasTexture((()=>{const n=makeNoise(21,6,3,6),n2=makeNoise(33,24,12,3);return paint(BIG?2048:1024,BIG?1024:512,(u,v,o)=>{const lat=90-v*180,al=Math.abs(lat);
 const f=.42+.25*Math.exp(-((lat/7)**2))-.25*Math.exp(-(((al-24)/8)**2))+.22*Math.exp(-(((al-55)/12)**2));const q=n(u,v)*.75+n2(u,v)*.25,a=smooth(1-f-.06,1-f+.2,q);o[0]=o[1]=o[2]=255;o[3]=a*235})})());
const moonCv=(()=>{const n=makeNoise(41,16,8,6),c=paint(1024,512,(u,v,o)=>{const q=n(u,v),g=128+q*70;o[0]=g;o[1]=g*.98;o[2]=g*.95}),x=c.getContext('2d'),W=1024,H=512;
 const el=(lat,lon,rl,ro,col)=>{const cx=(lon+180)/360*W,cy=(90-lat)/180*H,rx=ro/360*W/Math.max(.25,Math.cos(lat*D2R)),ry=rl/180*H;x.save();x.translate(cx,cy);x.scale(rx/ry,1);const g=x.createRadialGradient(0,0,ry*.25,0,0,ry);g.addColorStop(0,col);g.addColorStop(1,'rgba(60,60,66,0)');x.fillStyle=g;x.beginPath();x.arc(0,0,ry,0,TAU);x.fill();x.restore()};
 [[20,-55,16,18],[2,-60,14,16],[33,-45,10,10],[-8,-40,8,9],[33,-17,13,13],[28,17,8,8],[8,30,10,9],[17,59,6,6],[-8,51,8,7],[-15,35,5,5],[-21,-17,9,9],[-24,-39,5,5],[56,0,4,28],[13,4,4,4],[7,-31,6,6],[-10,-23,5,5],[27,148,4,4],[-57,162,7,9]].forEach(m=>el(m[0],m[1],m[2],m[3],'rgba(62,62,70,.8)'));
 const r=rng(9);for(let i=0;i<900;i++){const lat=(Math.asin(r()*2-1))*R2D,lon=r()*360-180,rad=Math.pow(r(),4)*9+1,cx=(lon+180)/360*W,cy=(90-lat)/180*H,sx=1/Math.max(.3,Math.cos(lat*D2R));
  x.save();x.translate(cx,cy);x.scale(sx,1);x.fillStyle='rgba(0,0,0,.13)';x.beginPath();x.arc(0,0,rad,0,TAU);x.fill();x.strokeStyle='rgba(255,255,255,.14)';x.lineWidth=1;x.beginPath();x.arc(-.4,-.4,rad,Math.PI*.9,Math.PI*1.9);x.stroke();x.restore()}
 const ray=(lat,lon,n,len)=>{const cx=(lon+180)/360*W,cy=(90-lat)/180*H;x.strokeStyle='rgba(255,255,255,.08)';x.lineWidth=2;for(let i=0;i<n;i++){const a=r()*TAU,l=len*(.5+r());x.beginPath();x.moveTo(cx,cy);x.lineTo(cx+Math.cos(a)*l*1.4,cy+Math.sin(a)*l);x.stroke()}x.fillStyle='rgba(255,255,255,.5)';x.beginPath();x.arc(cx,cy,3,0,TAU);x.fill()};
 ray(-43,-11,34,90);ray(10,-20,20,45);ray(8,-38,14,35);return c})();
const moonTex=new THREE.CanvasTexture(moonCv);
function planetTex(k){const n=makeNoise(k.length*7+3,8,4,5),n2=makeNoise(k.length*13,4,16,4),n3=makeNoise(k.length*29+1,32,16,4),W=k==='jupiter'||k==='saturn'||k==='sun'?1024:512,H=W/2;
 const F={mercury:(u,v,o)=>{const q=n(u,v),g=105+q*95;o[0]=g;o[1]=g*.94;o[2]=g*.86},
 venus:(u,v,o)=>{const q=n2(u+.05*Math.sin(v*18),v);o[0]=215+q*35;o[1]=180+q*35;o[2]=125+q*30},
 mars:(u,v,o)=>{const q=n(u,v),q2=n2(u,v);let r=175+q*45,g=88+q*30,b=55+q*20;if(q2>.58){r*=.72;g*=.72;b*=.75}if(v<.05||v>.95){r=g=b=235}o[0]=r;o[1]=g;o[2]=b},
 jupiter:(u,v,o)=>{const lat=(.5-v)*180,tb=n(u,v),y=lat+(tb-.5)*7+1.2*Math.sin(u*TAU*7+lat*.4)+(n3(u,v)-.5)*2.5,m=.5+.5*Math.sin(y*D2R*13.5),pol=smooth(40,70,Math.abs(lat));let r=233-m*62,g=222-m*95,bl=204-m*118;
  r=r*(1-pol*.35)+150*pol*.35;g=g*(1-pol*.35)+150*pol*.35;bl=bl*(1-pol*.35)+160*pol*.35;const dx=(u-.68)*3.2,dy=(lat+22)/5.2,dd=dx*dx+dy*dy;if(dd<1.6){const s2=smooth(1.6,.2,dd),sw=.75+.25*Math.sin(Math.atan2(dy,dx)*3+dd*6);r=r*(1-s2)+(196*sw)*s2;g=g*(1-s2)+(104*sw)*s2;bl=bl*(1-s2)+(74*sw)*s2}
  for(const[ou,ol]of[[.2,-33],[.45,-34],[.85,-35]]){const ex=(u-ou)*9,ey=(lat-ol)/1.6;if(ex*ex+ey*ey<1){r=g=245;bl=235}}o[0]=r;o[1]=g;o[2]=bl},
 saturn:(u,v,o)=>{const lat=(.5-v)*180,y=lat+(n(u,v)-.5)*3,m=.5+.5*Math.sin(y*D2R*11),pol=smooth(55,80,Math.abs(lat));o[0]=(228-m*26)*(1-pol*.25)+120*pol*.25;o[1]=(206-m*32)*(1-pol*.25)+150*pol*.25;o[2]=(158-m*36)*(1-pol*.2)+170*pol*.2},
 uranus:(u,v,o)=>{const m=n2(u,v);o[0]=165+m*20;o[1]=215+m*15;o[2]=222+m*10},
 neptune:(u,v,o)=>{const m=Math.sin(v*Math.PI*8+2*n(u,v))*.5+.5;let r=60+m*25,g=100+m*30,b=210+m*25;const dx=(u-.3)*4,dy=(v-.62)*9;if(dx*dx+dy*dy<1){r*=.55;g*=.55;b*=.7}o[0]=r;o[1]=g;o[2]=b},
 pluto:(u,v,o)=>{const q=n(u,v);let r=185+q*40,g=160+q*35,b=135+q*30;const dx=(u-.5)*3.2,dy=(v-.55)*4.5;if(dx*dx+dy*dy<1){r=g=232;b=222}else if(q<.42){r*=.6;g*=.5;b*=.45}o[0]=r;o[1]=g;o[2]=b},
 sun:(u,v,o)=>{const q=n(u,v),c=n3(u,v),gr=Math.pow(1-Math.abs(2*c-1),2);o[0]=255;o[1]=135+q*70+gr*45;o[2]=30+q*45+gr*40}};
 return new THREE.CanvasTexture(paint(W,H,F[k]))}
function glowTex(stops){const c=cnv(256,256),x=c.getContext('2d'),g=x.createRadialGradient(128,128,0,128,128,128);stops.forEach(s=>g.addColorStop(s[0],s[1]));x.fillStyle=g;x.fillRect(0,0,256,256);return new THREE.CanvasTexture(c)}
const sunSpriteTex=glowTex([[0,'rgba(255,255,250,1)'],[.36,'rgba(255,246,220,1)'],[.42,'rgba(255,210,120,.55)'],[.6,'rgba(255,170,60,.12)'],[1,'rgba(255,140,40,0)']]);
const glowT=glowTex([[0,'rgba(255,200,120,.55)'],[.25,'rgba(255,170,70,.2)'],[1,'rgba(255,140,40,0)']]);

// ---------- shaders ----------
const VS=`varying vec2 vUv;varying vec3 vN;varying vec3 vP;void main(){vUv=uv;vN=normalize(mat3(modelMatrix)*normal);vec4 w=modelMatrix*vec4(position,1.);vP=w.xyz;gl_Position=projectionMatrix*viewMatrix*w;}`;
const OVL=`float ovl(float rs,float rm,float d){if(d>=rs+rm)return 0.;if(d<=abs(rm-rs))return rm>=rs?1.:rm*rm/(rs*rs);
float a=acos(clamp((d*d+rs*rs-rm*rm)/(2.*d*rs),-1.,1.));float b=acos(clamp((d*d+rm*rm-rs*rs)/(2.*d*rm),-1.,1.));
float A=rs*rs*a+rm*rm*b-.5*sqrt(max(0.,(-d+rs+rm)*(d+rs-rm)*(d-rs+rm)*(d+rs+rm)));return clamp(A/(3.14159265*rs*rs),0.,1.);}
float sep(vec3 a,vec3 b){vec3 na=normalize(a),nb=normalize(b);return atan(length(cross(na,nb)),dot(na,nb));}`;
const EFS=`uniform sampler2D map;uniform sampler2D lights;uniform float hz;uniform vec3 haze;uniform vec3 sunDir;uniform vec3 ctr;uniform float scl;uniform vec3 moonRel;uniform float sunD;uniform float ecl;
varying vec2 vUv;varying vec3 vN;varying vec3 vP;${OVL}
void main(){vec3 n=normalize(vN);float mu=dot(n,sunDir);vec3 day=texture2D(map,vUv).rgb;float sh=1.;
if(ecl>.5&&mu>-.1){vec3 p=(vP-ctr)/scl;vec3 ts=sunDir*sunD-p;vec3 tm=moonRel-p;if(dot(ts,tm)>0.){sh=1.-ovl(${RSUN.toFixed(2)}/length(ts),${RMOON}/length(tm),sep(ts,tm));}}
float lit=smoothstep(-.1,.14,mu);vec3 Vd=normalize(cameraPosition-vP);float ocean=step(day.r*1.35+.03,day.b);
float spec=pow(max(dot(reflect(-sunDir,n),Vd),0.),55.)*.6*ocean;
vec3 dcol=day*(.16+.98*max(mu,0.))+vec3(1.,.95,.85)*spec*step(0.,mu);vec3 ncol=day*.04+vec3(.004,.01,.028)+texture2D(lights,vUv).rgb*vec3(1.,.82,.55)*1.3*(1.-lit*.97);
float tw=exp(-mu*mu*80.);vec3 c=mix(ncol,mix(ncol,dcol,sh),lit)+vec3(1.,.42,.16)*tw*.12*sh;
float rim=pow(1.-max(dot(n,Vd),0.),3.);c+=vec3(.3,.55,1.)*rim*.4*lit*(1.-hz);if(hz>.5){float dd=length(vP-cameraPosition);c=mix(c,haze,clamp(1.-exp(-dd*45.),0.,.93));}gl_FragColor=vec4(c,1.);}`;
const MFS=`uniform sampler2D map;uniform float bk;uniform float sa;uniform vec3 sunDir;uniform vec3 rc;uniform vec3 dc;uniform float k;uniform float sunD;uniform float ecl;
varying vec2 vUv;varying vec3 vN;varying vec3 vP;${OVL}
vec3 bumpN(vec3 p,vec3 n,float h){vec3 dpx=dFdx(p),dpy=dFdy(p);float dhx=dFdx(h),dhy=dFdy(h);vec3 r1=cross(dpy,n),r2=cross(n,dpx);float det=dot(dpx,r1);vec3 g=sign(det)*(dhx*r1+dhy*r2);return normalize(abs(det)*n-g);}
void main(){vec3 n0=normalize(vN);vec3 tx=texture2D(map,vUv).rgb;vec3 n=bumpN(vP,n0,dot(tx,vec3(.333))*bk);float mu0=dot(n0,sunDir);float mu=max(dot(n,sunDir),0.)*smoothstep(-.04,.04,mu0);float sh=1.;
if(ecl>.5){vec3 p=rc+(vP-dc)/k;vec3 ts=sunDir*sunD-p;vec3 te=-p;if(dot(ts,te)>0.){sh=1.-ovl(${RSUN.toFixed(2)}/length(ts),1.02/length(te),sep(ts,te));}}
vec3 c=tx*(mu*sh*1.2+.014);c+=tx*vec3(.62,.2,.07)*.32*(1.-sh)*smoothstep(-.15,.3,mu0);float lum=dot(c,vec3(.33));gl_FragColor=vec4(c,mix(1.,clamp(lum*6.,0.,1.),sa));}`;
const CFS=`uniform sampler2D map;uniform vec3 sunDir;varying vec2 vUv;varying vec3 vN;varying vec3 vP;void main(){vec4 t=texture2D(map,vUv);float mu=dot(normalize(vN),sunDir);float l=smoothstep(-.12,.25,mu);gl_FragColor=vec4(vec3(.04)+vec3(.96,.97,1.)*l*.95,t.a*(.15+.85*l));}`;
const AFS=`uniform vec3 sunDir;varying vec2 vUv;varying vec3 vN;varying vec3 vP;void main(){vec3 n=normalize(vN);vec3 Vd=normalize(cameraPosition-vP);float i=smoothstep(0.,.42,-dot(n,Vd));i=pow(i,1.6);float l=smoothstep(-.35,.35,dot(n,sunDir));vec3 c=mix(vec3(1.,.5,.2),vec3(.35,.62,1.),smoothstep(0.,.5,dot(n,sunDir)));gl_FragColor=vec4(c*i*l*1.1,1.);}`;
function earthMat(){return new THREE.ShaderMaterial({uniforms:{map:{value:eTex},lights:{value:lTex},hz:{value:0},haze:{value:new THREE.Color(0x9fc0e8)},sunDir:{value:V()},ctr:{value:V()},scl:{value:1},moonRel:{value:V()},sunD:{value:23481},ecl:{value:0}},vertexShader:VS,fragmentShader:EFS})}
function moonMat(){return new THREE.ShaderMaterial({extensions:{derivatives:true},transparent:true,uniforms:{bk:{value:.008},sa:{value:0},map:{value:moonTex},sunDir:{value:V()},rc:{value:V()},dc:{value:V()},k:{value:1},sunD:{value:23481},ecl:{value:0}},vertexShader:VS,fragmentShader:MFS})}
const cloudMat=()=>new THREE.ShaderMaterial({uniforms:{map:{value:cloudTex},sunDir:{value:V()}},vertexShader:VS,fragmentShader:CFS,transparent:true,depthWrite:false});
const atmoMat=()=>new THREE.ShaderMaterial({uniforms:{sunDir:{value:V()}},vertexShader:VS,fragmentShader:AFS,side:THREE.BackSide,blending:THREE.AdditiveBlending,transparent:true,depthWrite:false});

// ---------- stars ----------
// name, RA h, Dec °, mag, spectral class, distance ly, constellation (J2000)
const STARCAT=[
['Sirius',6.7525,-16.716,-1.46,'A',8.6,'CMa'],['Canopus',6.3992,-52.696,-.74,'F',310,'Car'],['Arcturus',14.261,19.182,-.05,'K',37,'Boo'],['AlphaCen',14.66,-60.834,-.27,'G',4.37,'Cen'],['Vega',18.6156,38.784,.03,'A',25,'Lyr'],
['Capella',5.2782,45.998,.08,'G',43,'Aur'],['Rigel',5.2423,-8.202,.13,'B',860,'Ori'],['Procyon',7.655,5.225,.34,'F',11.5,'CMi'],['Achernar',1.6286,-57.237,.46,'B',139,'Eri'],['Betelgeuse',5.9195,7.407,.5,'M',550,'Ori'],
['Hadar',14.0637,-60.373,.61,'B',390,'Cen'],['Altair',19.8464,8.868,.76,'A',16.7,'Aql'],['Acrux',12.4433,-63.099,.77,'B',320,'Cru'],['Aldebaran',4.5987,16.509,.86,'K',65,'Tau'],['Antares',16.4901,-26.432,.96,'M',550,'Sco'],
['Spica',13.4199,-11.161,.97,'B',250,'Vir'],['Pollux',7.7553,28.026,1.14,'K',34,'Gem'],['Fomalhaut',22.9608,-29.622,1.16,'A',25,'PsA'],['Deneb',20.6905,45.28,1.25,'A',2600,'Cyg'],['Mimosa',12.7954,-59.689,1.25,'B',280,'Cru'],
['Regulus',10.1395,11.967,1.35,'B',79,'Leo'],['Adhara',6.9771,-28.972,1.5,'B',430,'CMa'],['Castor',7.5767,31.888,1.58,'A',51,'Gem'],['Gacrux',12.5194,-57.113,1.63,'M',88,'Cru'],['Shaula',17.5601,-37.104,1.62,'B',570,'Sco'],
['Bellatrix',5.4189,6.35,1.64,'B',250,'Ori'],['Elnath',5.4382,28.608,1.65,'B',130,'Tau'],['Miaplacidus',9.22,-69.717,1.67,'A',113,'Car'],['Alnilam',5.6036,-1.202,1.69,'B',2000,'Ori'],['Alnair',22.1372,-46.961,1.73,'B',101,'Gru'],
['Alnitak',5.6793,-1.943,1.77,'O',1260,'Ori'],['Alioth',12.9005,55.96,1.77,'A',83,'UMa'],['Mirfak',3.4054,49.861,1.79,'F',510,'Per'],['Dubhe',11.0621,61.751,1.79,'K',123,'UMa'],['Wezen',7.1399,-26.393,1.84,'F',1600,'CMa'],
['Kaus Australis',18.4029,-34.385,1.85,'B',143,'Sgr'],['Avior',8.3752,-59.51,1.86,'K',630,'Car'],['Alkaid',13.7923,49.313,1.86,'B',104,'UMa'],['Sargas',17.6219,-42.998,1.87,'F',270,'Sco'],['Menkalinan',5.9921,44.948,1.9,'A',81,'Aur'],
['Atria',16.8111,-69.028,1.91,'K',390,'TrA'],['Alhena',6.6285,16.399,1.92,'A',109,'Gem'],['Peacock',20.4275,-56.735,1.94,'B',180,'Pav'],['Alsephina',8.745,-54.709,1.96,'A',80,'Vel'],['Polaris',2.5303,89.264,1.98,'F',430,'UMi'],
['Mirzam',6.3783,-17.956,1.98,'B',490,'CMa'],['Alphard',9.4598,-8.659,1.98,'K',180,'Hya'],['Hamal',2.1196,23.462,2,'K',66,'Ari'],['Diphda',.7265,-17.987,2.04,'K',96,'Cet'],['Nunki',18.921,-26.297,2.05,'B',228,'Sgr'],
['Mirach',1.1622,35.621,2.05,'M',200,'And'],['Alpheratz',.1398,29.091,2.06,'B',97,'And'],['Menkent',14.1114,-36.37,2.06,'K',59,'Cen'],['Saiph',5.7959,-9.67,2.09,'B',650,'Ori'],['Kochab',14.8451,74.156,2.08,'K',130,'UMi'],
['Rasalhague',17.5822,12.56,2.08,'A',49,'Oph'],['Algieba',10.3329,19.842,2.08,'K',130,'Leo'],['Algol',3.1361,40.956,2.1,'B',90,'Per'],['Almach',2.065,42.33,2.1,'K',350,'And'],['Denebola',11.8177,14.572,2.14,'A',36,'Leo'],
['Navi',.9451,60.717,2.2,'B',550,'Cas'],['Naos',8.0597,-40.003,2.21,'O',1080,'Pup'],['Suhail',9.1333,-43.433,2.21,'K',545,'Vel'],['Alphecca',15.5781,26.715,2.22,'A',75,'CrB'],['Mizar',13.3988,54.925,2.23,'A',83,'UMa'],
['Sadr',20.3705,40.257,2.23,'F',1800,'Cyg'],['Eltanin',17.9434,51.489,2.24,'K',154,'Dra'],['Schedar',.6751,56.537,2.24,'K',228,'Cas'],['Caph',.1529,59.15,2.28,'F',54,'Cas'],['Dschubba',16.0056,-22.622,2.29,'B',490,'Sco'],
['Merak',11.0307,56.382,2.37,'A',79,'UMa'],['Izar',14.7498,27.074,2.37,'K',200,'Boo'],['Enif',21.7364,9.875,2.39,'K',690,'Peg'],['Ankaa',.4381,-42.306,2.4,'K',85,'Phe'],['Scheat',23.0629,28.083,2.42,'M',196,'Peg'],
['Phecda',11.8972,53.695,2.44,'A',83,'UMa'],['Aludra',7.4016,-29.303,2.45,'B',2000,'CMa'],['Alderamin',21.3097,62.586,2.45,'A',49,'Cep'],['Markab',23.0794,15.205,2.48,'B',140,'Peg'],['Gienah',20.7702,33.97,2.48,'K',72,'Cyg'],
['Menkar',3.038,4.09,2.54,'M',250,'Cet'],['Acrab',16.0906,-19.806,2.56,'B',400,'Sco'],['Zosma',11.2351,20.524,2.56,'A',58,'Leo'],['Ascella',19.0435,-29.88,2.6,'A',88,'Sgr'],['Unukalhai',15.7378,6.426,2.63,'K',74,'Ser'],
['Ruchbah',1.4303,60.235,2.68,'A',99,'Cas'],['Lesath',17.5127,-37.296,2.7,'B',580,'Sco'],['Kaus Media',18.3499,-29.828,2.72,'K',350,'Sgr'],['Tarazed',19.771,10.613,2.72,'K',400,'Aql'],['Porrima',12.6943,-1.449,2.74,'F',38,'Vir'],
['Kornephoros',16.5037,21.49,2.77,'G',139,'Her'],['Rastaban',17.5072,52.301,2.79,'G',380,'Dra'],['Imai',12.252,-58.749,2.8,'B',345,'Cru'],['Kaus Borealis',18.4662,-25.421,2.81,'K',78,'Sgr'],['Algenib',.2206,15.184,2.83,'B',390,'Peg'],
['Vindemiatrix',13.0363,10.959,2.85,'G',110,'Vir'],['Fawaris',19.7496,45.131,2.87,'B',165,'Cyg'],['Alcyone',3.7914,24.105,2.87,'B',440,'Tau'],['Gomeisa',7.4525,8.289,2.89,'B',160,'CMi'],['Cor Caroli',12.9338,38.318,2.9,'A',110,'CVn'],
['Alnasl',18.0968,-30.424,2.98,'K',96,'Sgr'],['Pherkad',15.3455,71.834,3,'A',487,'UMi'],['Mira',2.3224,-2.978,3,'M',300,'Cet'],['Albireo',19.512,27.96,3.05,'K',430,'Cyg'],['Sulafat',18.9824,32.69,3.25,'B',620,'Lyr'],
['Megrez',12.257,57.033,3.31,'A',81,'UMa'],['Chertan',11.2373,15.43,3.33,'A',165,'Leo'],['Segin',1.9066,63.67,3.35,'B',410,'Cas'],['Rasalgethi',17.2441,14.39,3.48,'M',360,'Her'],['TauCeti',1.7345,-15.937,3.5,'G',11.9,'Cet'],
['Sheliak',18.8347,33.363,3.52,'B',960,'Lyr'],['Thuban',14.0731,64.376,3.65,'A',300,'Dra'],['Alshain',19.9219,6.407,3.71,'G',44,'Aql'],['EpsEri',3.5488,-9.458,3.73,'K',10.5,'Eri'],['MuCep',21.7252,58.78,4,'M',3000,'Cep'],
['EtaCar',10.7349,-59.684,4.5,'O',7500,'Car'],['Cyg61',21.1146,38.749,5.2,'K',11.4,'Cyg'],['SigmaOct',21.1465,-88.956,5.45,'F',270,'Oct'],['VYCMa',7.3825,-25.767,7.9,'M',3900,'CMa'],['UYSct',18.4605,-12.466,9,'M',5900,'Sct'],
['Barnard',17.9634,4.693,9.5,'M',5.96,'Oph'],['Proxima',14.4953,-62.679,11.1,'M',4.24,'Cen']];
const STARNAME={Sirius:'Syriusz|Sirius|Sirius|Sirio|Sirius|Сіріус',Vega:'Wega|Vega|Wega|Vega|Véga|Вега',Arcturus:'Arktur|Arcturus|Arktur|Arturo|Arcturus|Арктур',Canopus:'Kanopus|Canopus|Canopus|Canopus|Canopus|Канопус',
 Procyon:'Procjon|Procyon|Prokyon|Proción|Procyon|Процйон',Betelgeuse:'Betelgeza|Betelgeuse|Beteigeuze|Betelgeuse|Bételgeuse|Бетельгейзе',Spica:'Spika|Spica|Spica|Espiga|Spica|Спіка',Pollux:'Polluks|Pollux|Pollux|Pólux|Pollux|Поллукс',
 Castor:'Kastor|Castor|Kastor|Cástor|Castor|Кастор',Polaris:'Gwiazda Polarna|Polaris|Polarstern|Estrella Polar|Étoile polaire|Полярна зоря',Rigel:'Rigel|Rigel|Rigel|Rigel|Rigel|Рігель',Capella:'Kapella|Capella|Kapella|Capella|Capella|Капелла',
 Aldebaran:'Aldebaran|Aldebaran|Aldebaran|Aldebarán|Aldébaran|Альдебаран',Antares:'Antares|Antares|Antares|Antares|Antarès|Антарес',Deneb:'Deneb|Deneb|Deneb|Deneb|Deneb|Денеб',Altair:'Altair|Altair|Altair|Altair|Altaïr|Альтаїр',Regulus:'Regulus|Regulus|Regulus|Régulo|Régulus|Регул',
 AlphaCen:'α Centauri|Alpha Centauri|Alpha Centauri|Alfa Centauri|Alpha du Centaure|Альфа Центавра',Proxima:'Proxima Centauri|Proxima Centauri|Proxima Centauri|Próxima Centauri|Proxima du Centaure|Проксима Центавра',
 Barnard:'Gwiazda Barnarda|Barnard\'s Star|Barnards Pfeilstern|Estrella de Barnard|Étoile de Barnard|Зоря Барнарда',TauCeti:'Tau Ceti|Tau Ceti|Tau Ceti|Tau Ceti|Tau Ceti|Тау Кита',EpsEri:'Epsilon Eridani|Epsilon Eridani|Epsilon Eridani|Épsilon Eridani|Epsilon Eridani|Епсилон Ерідана',
 Cyg61:'61 Cygni|61 Cygni|61 Cygni|61 Cygni|61 Cygni|61 Лебедя',EtaCar:'Eta Carinae|Eta Carinae|Eta Carinae|Eta Carinae|Êta Carinae|Ета Кіля',VYCMa:'VY Canis Majoris|VY Canis Majoris|VY Canis Majoris|VY Canis Majoris|VY Canis Majoris|VY Великого Пса',
 UYSct:'UY Scuti|UY Scuti|UY Scuti|UY Scuti|UY Scuti|UY Щита',SigmaOct:'σ Octantis (Polaris Australis)|σ Octantis (Polaris Australis)|σ Octantis (Polaris Australis)|σ Octantis (Polaris Australis)|σ Octantis (Polaris Australis)|σ Октанта',
 MuCep:'Gwiazda Granatowa (μ Cephei)|Garnet Star (μ Cephei)|Granatstern (μ Cephei)|Estrella Granate (μ Cephei)|Étoile Grenat (μ Cephei)|Гранатова зоря (μ Цефея)',Mira:'Mira Ceti|Mira|Mira|Mira|Mira|Міра',Algol:'Algol|Algol|Algol|Algol|Algol|Алголь',Imai:'δ Crucis|δ Crucis|δ Crucis|δ Crucis|δ Crucis|δ Південного Хреста'};
const CONN={And:'Andromeda',Aql:'Aquila',Ari:'Aries',Aur:'Auriga',Boo:'Boötes',CMa:'Canis Major',CMi:'Canis Minor',CVn:'Canes Venatici',Car:'Carina',Cas:'Cassiopeia',Cen:'Centaurus',Cep:'Cepheus',Cet:'Cetus',CrB:'Corona Borealis',Cru:'Crux',Cyg:'Cygnus',Dra:'Draco',Eri:'Eridanus',Gem:'Gemini',Gru:'Grus',Her:'Hercules',Hya:'Hydra',Leo:'Leo',Lyr:'Lyra',Oct:'Octans',Oph:'Ophiuchus',Ori:'Orion',Pav:'Pavo',Peg:'Pegasus',Per:'Perseus',Phe:'Phoenix',PsA:'Piscis Austrinus',Pup:'Puppis',Sco:'Scorpius',Sct:'Scutum',Ser:'Serpens',Sgr:'Sagittarius',Tau:'Taurus',TrA:'Triangulum Australe',UMa:'Ursa Major',UMi:'Ursa Minor',Vel:'Vela',Vir:'Virgo'};
const starName=k=>STARNAME[k]?pick(STARNAME[k]):k;
const SPC={O:[.7,.8,1],B:[.76,.86,1],A:[.92,.95,1],F:[1,.98,.9],G:[1,.93,.78],K:[1,.8,.58],M:[1,.62,.44]};
const BRIGHT=STARCAT.map(s=>[s[0],s[1],s[2],clamp(5.4-s[3]*1.05,1.1,6.6)]);
const CON=[['Alkaid','Mizar'],['Mizar','Alioth'],['Alioth','Megrez'],['Megrez','Phecda'],['Phecda','Merak'],['Merak','Dubhe'],['Dubhe','Megrez'],
 ['Betelgeuse','Bellatrix'],['Betelgeuse','Alnitak'],['Bellatrix','Mintaka'],['Mintaka','Alnilam'],['Alnilam','Alnitak'],['Alnitak','Saiph'],['Mintaka','Rigel'],['Rigel','Saiph'],['Acrux','Gacrux'],['Mimosa','Imai'],
 ['Caph','Schedar'],['Schedar','Navi'],['Navi','Ruchbah'],['Ruchbah','Segin'],['Deneb','Sadr'],['Sadr','Albireo'],['Gienah','Sadr'],['Sadr','Fawaris'],['Vega','Sheliak'],['Sheliak','Sulafat'],['Sulafat','Vega'],
 ['Regulus','Algieba'],['Algieba','Zosma'],['Zosma','Denebola'],['Denebola','Chertan'],['Chertan','Regulus'],['Antares','Dschubba'],['Dschubba','Acrab'],['Antares','Sargas'],['Sargas','Shaula'],['Shaula','Lesath'],
 ['Aldebaran','Elnath'],['Castor','Pollux'],['Pollux','Alhena'],['Sirius','Mirzam'],['Sirius','Adhara'],['Adhara','Wezen'],['Wezen','Aludra'],['Polaris','Kochab'],['Kochab','Pherkad'],
 ['Markab','Scheat'],['Scheat','Alpheratz'],['Alpheratz','Algenib'],['Algenib','Markab'],['Alpheratz','Mirach'],['Mirach','Almach'],['Mirfak','Algol'],['Capella','Menkalinan'],['Capella','Elnath'],['Arcturus','Izar'],
 ['Kaus Australis','Kaus Media'],['Kaus Media','Kaus Borealis'],['Kaus Borealis','Nunki'],['Nunki','Ascella'],['Ascella','Kaus Australis'],['Kaus Media','Alnasl'],['Alnasl','Kaus Australis'],['Altair','Tarazed'],['Altair','Alshain'],['AlphaCen','Hadar'],['Eltanin','Rastaban']];
if(!STARCAT.some(s=>s[0]==='Mintaka')){STARCAT.push(['Mintaka',5.533,-.299,2.23,'O',1200,'Ori']);BRIGHT.push(['Mintaka',5.533,-.299,clamp(5.4-2.23*1.05,1.1,6.6)])}

const starV=(raH,dec,r,v)=>{const a=raH*15*D2R,d=dec*D2R;return v.set(Math.cos(d)*Math.cos(a)*r,Math.sin(d)*r,-Math.cos(d)*Math.sin(a)*r)};
function pointMat(){return new THREE.ShaderMaterial({uniforms:{op:{value:1},pr:{value:R.getPixelRatio()}},transparent:true,depthWrite:false,
  vertexShader:`attribute float size;attribute vec3 color;varying vec3 vC;uniform float pr;void main(){vC=color;gl_Position=projectionMatrix*modelViewMatrix*vec4(position,1.);gl_PointSize=size*pr*1.3;}`,
  fragmentShader:`uniform float op;varying vec3 vC;void main(){float d=length(gl_PointCoord-.5);float a=smoothstep(.5,.05,d);gl_FragColor=vec4(vC,a*op);}`})}
const SCOL={Betelgeuse:[1,.62,.42],Antares:[1,.55,.4],Aldebaran:[1,.74,.5],Arcturus:[1,.82,.6],Gacrux:[1,.66,.46],Dubhe:[1,.86,.66],Capella:[1,.94,.78],Polaris:[1,.95,.84],Rigel:[.76,.86,1],Sirius:[.86,.92,1],Vega:[.84,.9,1],Deneb:[.9,.94,1],Achernar:[.78,.87,1],Acrux:[.78,.87,1],Mimosa:[.78,.87,1],Hadar:[.8,.88,1],Bellatrix:[.8,.88,1],Alnitak:[.8,.88,1],Alnilam:[.8,.88,1],Mintaka:[.8,.88,1],Saiph:[.8,.88,1],Canopus:[1,.98,.92],AlphaCen:[1,.95,.82],Altair:[.95,.96,1]};
function gal2eq(l,b){const L=l*D2R,B=b*D2R,ag=192.85948*D2R,dg=27.12825*D2R,ln=122.93192*D2R,d=Math.asin(Math.sin(B)*Math.sin(dg)+Math.cos(B)*Math.cos(dg)*Math.cos(ln-L)),ra=ag+Math.atan2(Math.cos(B)*Math.sin(ln-L),Math.sin(B)*Math.cos(dg)-Math.cos(B)*Math.sin(dg)*Math.cos(ln-L));return[n360(ra*R2D)/15,d*R2D]}
function makeMilky(rad){const N=BIG?22000:12000,r=rng(13),dust=makeNoise(57,24,6,4),gs=()=>Math.sqrt(-2*Math.log(r()+1e-9))*Math.cos(TAU*r()),pos=[],col=[],siz=[],v=V();
 for(let i=0;i<N;i++){const l=r()<.45?clamp(gs()*38,-179,179):r()*360-180,bulge=Math.exp(-((l/28)**2)),b=gs()*(2.4+5.5*bulge);let br=.07+.2*Math.exp(-((l/45)**2))+.05*r();
  if(Math.abs(b)<3.2&&Math.abs(l)<75&&dust((l+180)/360,(b+10)/20)>.5)br*=.22;const e=gal2eq(l,b);starV(e[0],e[1],rad,v);pos.push(v.x,v.y,v.z);const w=bulge*.7;col.push(br*(.75+.25*w+.1),br*(.8+.1*w),br*(1-.25*w));siz.push(1.6+r()*2.6)}
 const g=new THREE.BufferGeometry();g.setAttribute('position',new THREE.Float32BufferAttribute(pos,3));g.setAttribute('color',new THREE.Float32BufferAttribute(col,3));g.setAttribute('size',new THREE.Float32BufferAttribute(siz,1));
 const mat=pointMat();mat.blending=THREE.AdditiveBlending;const p=new THREE.Points(g,mat);p.frustumCulled=false;return{p,mat}}
function makeStars(rad){const N=3000,r=rng(7),pos=[],col=[],siz=[];
 for(let i=0;i<N;i++){const z=r()*2-1,a=r()*TAU,s=Math.sqrt(1-z*z);pos.push(s*Math.cos(a)*rad,z*rad,s*Math.sin(a)*rad);const m=Math.pow(r(),4);siz.push(.8+m*2.6);const q=r(),c=q<.2?[1,.78,.58]:q<.45?[1,.93,.82]:q<.75?[.96,.97,1]:[.78,.86,1];col.push(c[0],c[1],c[2])}
 const v=V();for(const s of BRIGHT){starV(s[1],s[2],rad,v);pos.push(v.x,v.y,v.z);siz.push(s[3]);const sc=STARCAT.find(x=>x[0]===s[0]),c=sc?SPC[sc[4]]:[1,.97,.92],f=sc&&sc[3]>6?.4:1;col.push(c[0]*f,c[1]*f,c[2]*f)}
 const mw=makeMilky(rad*1.01);
 const g=new THREE.BufferGeometry();g.setAttribute('position',new THREE.Float32BufferAttribute(pos,3));g.setAttribute('color',new THREE.Float32BufferAttribute(col,3));g.setAttribute('size',new THREE.Float32BufferAttribute(siz,1));
 const mat=pointMat();
 const grp=new THREE.Group(),pts=new THREE.Points(g,mat);pts.frustumCulled=false;grp.add(pts);grp.add(mw.p);
 const lp=[];const idx=n=>BRIGHT.find(b=>b[0]===n);for(const[a,b]of CON){const A=idx(a),B=idx(b);lp.push(starV(A[1],A[2],rad*.999,V()),starV(B[1],B[2],rad*.999,V()))}
 const lm=new THREE.LineBasicMaterial({color:0x7fa8ff,transparent:true,opacity:.3,depthWrite:false}),ls=new THREE.LineSegments(new THREE.BufferGeometry().setFromPoints(lp),lm);ls.frustumCulled=false;grp.add(ls);
 return{grp,mat,lm,rad,mw}}
const starsA=makeStars(9e4),starsB=makeStars(2e4);SA.add(starsA.grp);SB.add(starsB.grp);
const skyMat=new THREE.ShaderMaterial({uniforms:{up:{value:V()},sun:{value:V()}},side:THREE.BackSide,depthWrite:false,vertexShader:`varying vec3 vD;void main(){vD=position;gl_Position=projectionMatrix*modelViewMatrix*vec4(position,1.);}`,
 fragmentShader:`uniform vec3 up;uniform vec3 sun;varying vec3 vD;void main(){vec3 d=normalize(vD);float h=dot(d,up),sh=dot(sun,up),day=smoothstep(-.18,.12,sh),tw=exp(-pow((sh+.02)/.09,2.)),mu=max(dot(d,sun),0.),hh=clamp(h,0.,1.);
 vec3 zen=mix(vec3(.003,.006,.018),vec3(.15,.34,.76),day),hor=mix(vec3(.018,.026,.05),vec3(.6,.75,.93),day);vec3 c=mix(hor,zen,pow(hh,.45));
 c+=vec3(1.,.42,.14)*tw*pow(1.-hh,4.)*(.3+.7*pow(mu,3.));c+=vec3(1.,.92,.75)*pow(mu,220.)*day*1.4+vec3(1.,.8,.55)*pow(mu,10.)*.22*(day+tw);
 if(h<0.)c*=mix(1.,.4,clamp(-h*8.,0.,1.));gl_FragColor=vec4(c,1.);}`});
const skyDome=new THREE.Mesh(new THREE.SphereGeometry(1.2e4,64,32),skyMat);skyDome.renderOrder=-10;skyDome.frustumCulled=false;skyDome.visible=false;SB.add(skyDome);
function hazeCol(sa,out){const day=smooth(-.18,.12,sa),tw=Math.exp(-(((sa+.02)/.09)**2));return out.setRGB(.018+.58*day+.3*tw,.026+.72*day+.14*tw,.05+.88*day+.05*tw)}

// ---------- geometry helpers ----------
const lineMat=(c,o)=>new THREE.LineBasicMaterial({color:c,transparent:true,opacity:o,depthWrite:false});
function latPts(lat,r){const p=[];for(let i=0;i<=180;i++)p.push(ll2v(lat,-180+2*i,r,V()));return p}
function makeGrid(){const g=new THREE.Group(),add=(p,c,o)=>g.add(new THREE.Line(new THREE.BufferGeometry().setFromPoints(p),lineMat(c,o)));
 for(let la=-60;la<=60;la+=30)if(la)add(latPts(la,1.002),0xffffff,.16);
 for(let lo=-180;lo<180;lo+=30){const p=[];for(let i=0;i<=90;i++)p.push(ll2v(-90+i*2,lo,1.002,V()));add(p,0xffffff,lo===0?.4:.16)}
 add(latPts(0,1.003),0xff6a5d,.85);add(latPts(23.44,1.003),0xffc247,.85);add(latPts(-23.44,1.003),0xffc247,.85);add(latPts(66.56,1.003),0x7fd8ff,.85);add(latPts(-66.56,1.003),0x7fd8ff,.85);return g}
function makeAxis(){const g=new THREE.Group();g.add(new THREE.Line(new THREE.BufferGeometry().setFromPoints([V().set(0,-1.7,0),V().set(0,1.7,0)]),lineMat(0xffd68a,.9)));
 const cone=new THREE.Mesh(new THREE.ConeGeometry(.05,.14,12),new THREE.MeshBasicMaterial({color:0xffd68a}));cone.position.y=1.72;g.add(cone);return g}
function makeEarth(segs){const tilt=new THREE.Group(),spin=new THREE.Group(),mat=earthMat(),mesh=new THREE.Mesh(new THREE.SphereGeometry(1,segs,segs/2),mat);spin.add(mesh);tilt.add(spin);
 const cm=cloudMat(),clouds=new THREE.Mesh(new THREE.SphereGeometry(1.008,segs,segs/2),cm);spin.add(clouds);
 const am=atmoMat(),atmo=new THREE.Mesh(new THREE.SphereGeometry(1.06,64,32),am);tilt.add(atmo);
 const grid=makeGrid();spin.add(grid);const axis=makeAxis();tilt.add(axis);return{tilt,spin,mesh,mat,clouds,cm,atmo,am,grid,axis}}

// ================= scene B: Earth & Moon =================
const EB=makeEarth(160);SB.add(EB.tilt);
const MB={grp:new THREE.Group(),mat:moonMat()};MB.mesh=new THREE.Mesh(new THREE.SphereGeometry(RMOON,96,48),MB.mat);MB.mesh.rotation.y=-Math.PI/2;MB.grp.add(MB.mesh);SB.add(MB.grp);
const sunSpr=new THREE.Sprite(new THREE.SpriteMaterial({map:sunSpriteTex,depthWrite:false,transparent:true}));SB.add(sunSpr);
const sunGlow=new THREE.Sprite(new THREE.SpriteMaterial({map:glowT,blending:THREE.AdditiveBlending,depthWrite:false,transparent:true,opacity:.7}));SB.add(sunGlow);
const moonOrbit=new THREE.Line(new THREE.BufferGeometry(),lineMat(0x9fb7d9,.45));moonOrbit.frustumCulled=false;SB.add(moonOrbit);
const nodeLine=new THREE.Line(new THREE.BufferGeometry(),new THREE.LineDashedMaterial({color:0x9fb7d9,dashSize:1.5,gapSize:1.5,transparent:true,opacity:.35}));SB.add(nodeLine);
// shadow cones
const coneMat=(c,o)=>new THREE.MeshBasicMaterial({color:c,transparent:true,opacity:o,depthWrite:false,side:THREE.DoubleSide});
function coneGeo(r0,r1){const g=new THREE.CylinderGeometry(r1,r0,1,48,1,true);g.translate(0,.5,0);return g}
const cones=new THREE.Group();SB.add(cones);
const eUmb=new THREE.Mesh(coneGeo(1,0),coneMat(0x000000,.42)),ePen=new THREE.Mesh(coneGeo(1,1+90*(RSUN+1)/23481),coneMat(0x223355,.16)),mUmb=new THREE.Mesh(coneGeo(1,0),coneMat(0x000000,.5)),mPen=new THREE.Mesh(coneGeo(RMOON,RMOON+70*(RSUN+RMOON)/23481),coneMat(0x223355,.18));mPen.scale.set(1,70,1);
cones.add(eUmb,ePen,mUmb,mPen);
// sun rays
const rays=new THREE.Group();(()=>{const p=[];for(const[x,y]of[[0,0],[.6,0],[-.6,0],[0,.6],[0,-.6],[.95,.3],[-.95,-.3],[1.4,0],[-1.4,0],[0,1.4],[0,-1.4]]){const hit=x*x+y*y<1,z1=hit?Math.sqrt(1-x*x-y*y):-30;p.push(V().set(x,y,40),V().set(x,y,z1))}
 rays.add(new THREE.LineSegments(new THREE.BufferGeometry().setFromPoints(p),lineMat(0xffcf73,.55)))})();SB.add(rays);
// gravity arrows
const gravG=new THREE.Group();(()=>{for(let i=0;i<26;i++){const lat=Math.asin(2*((i+.5)/26)-1)*R2D,lon=i*137.5;const n=ll2v(lat,lon,1,V());gravG.add(new THREE.ArrowHelper(n.clone().negate(),n.clone().multiplyScalar(1.38),.32,0x6fe3a6,.1,.06))}})();EB.spin.add(gravG);
// satellites
const satG=new THREE.Group();EB.tilt.add(satG);
function satEq(s,u,r,v){const i=s.inc*D2R,O=s.raan*D2R,x=Math.cos(u),y=Math.sin(u),y1=y*Math.cos(i),z1=y*Math.sin(i),xe=x*Math.cos(O)-y1*Math.sin(O),ye=x*Math.sin(O)+y1*Math.cos(O);return v.set(xe*r,z1*r,-ye*r)}
const _sq=new THREE.Vector3(),_sz=new THREE.Vector3(0,0,-1);
// simple satellite models (unit size ~1, scaled per orbit)
const SATM=(()=>{const box=new THREE.BoxGeometry(1,1,1.4),pan=new THREE.BoxGeometry(2.6,.05,1),arm=new THREE.BoxGeometry(.9,.08,.08),dish=new THREE.ConeGeometry(.75,.35,20,1,true),tr=new THREE.BoxGeometry(7,.25,.25),mod=new THREE.CylinderGeometry(.35,.35,2.2,12),
 gold=new THREE.MeshBasicMaterial({color:0xd8b24f}),silver=new THREE.MeshBasicMaterial({color:0xc9ced6}),panel=new THREE.MeshBasicMaterial({color:0x2348a8,side:THREE.DoubleSide}),panEdge=new THREE.MeshBasicMaterial({color:0x6f8fd8}),white=new THREE.MeshBasicMaterial({color:0xf2f2f2,side:THREE.DoubleSide});
 const M=(g,m,x=0,y=0,z=0)=>{const o=new THREE.Mesh(g,m);o.position.set(x,y,z);return o};
 return function(kind,accent){const G=new THREE.Group(),acc=new THREE.MeshBasicMaterial({color:accent});
  if(kind==='iss'){G.add(M(tr,silver));for(const x of[-3.1,-2.2,2.2,3.1])for(const z of[-1.3,1.3]){const p=M(pan,panel,x,0,z);p.scale.set(.32,1,2.2);G.add(p)}const m1=M(mod,white,0,0,0);m1.rotation.x=Math.PI/2;G.add(m1);G.add(M(new THREE.BoxGeometry(.5,.5,.5),acc,0,.4,0));return G}
  G.add(M(box,kind==='gnss'?silver:gold));const a1=M(arm,silver,-.95,0,0),a2=M(arm,silver,.95,0,0);G.add(a1,a2);
  const p1=M(pan,panel,-2.7,0,0),p2=M(pan,panel,2.7,0,0);G.add(p1,p2);G.add(M(new THREE.BoxGeometry(.3,.3,.3),acc,0,.62,0));
  if(kind==='tv'||kind==='wx'){const d=M(dish,white,0,0,-1.05);d.rotation.x=Math.PI/2;G.add(d)}
  if(kind==='gnss'){const ant=M(new THREE.BoxGeometry(.7,.7,.25),white,0,0,-.85);G.add(ant)}
  return G}})();
const SATC={leo:0x7fdcff,wx:0x9dffa8,tv:0xffd68a,gps:0x7cff7c,gal:0x8fa8ff};S.satOn={leo:1,wx:1,tv:1,gps:1,gal:1};let geoRing=false;
for(const s of SATS){const r=1+s.alt/RE,c=SATC[s.g];if(s.line!==false&&!(s.geo&&geoRing)){const p=[];for(let i=0;i<=180;i++)p.push(satEq(s,i/180*TAU,r,V()));s.line=new THREE.Line(new THREE.BufferGeometry().setFromPoints(p),lineMat(c,s.geo?.25:.3));satG.add(s.line);if(s.geo)geoRing=true}else s.line=null;
 s.dot=SATM(s.id==='iss'?'iss':s.g==='gps'||s.g==='gal'?'gnss':s.g,c);s.dot.scale.setScalar(s.id==='iss'?.006:s.alt>2e4?.014:.007);satG.add(s.dot);s.pos=V();if(s.lbl===undefined)s.lbl=true}
// place pin
const pin=new THREE.Mesh(new THREE.ConeGeometry(.012,.05,10),new THREE.MeshBasicMaterial({color:0xe5322d}));EB.spin.add(pin);
// flight route
const route=new THREE.Line(new THREE.BufferGeometry(),lineMat(0xff7a59,1));route.visible=false;EB.spin.add(route);
// cannon
const CN={on:false,p:V(),v:V(),n:0,max:9000,warp:240,acc:0,t:0};
const trailPos=new Float32Array(CN.max*3),trail=new THREE.Line(new THREE.BufferGeometry(),lineMat(0xff9f43,.95));trail.geometry.setAttribute('position',new THREE.BufferAttribute(trailPos,3));trail.geometry.setDrawRange(0,0);trail.frustumCulled=false;SB.add(trail);
const ball=new THREE.Mesh(new THREE.SphereGeometry(.03,12,8),new THREE.MeshBasicMaterial({color:0xffc27a}));ball.visible=false;SB.add(ball);
const mtn=new THREE.Mesh(new THREE.ConeGeometry(.03,.04,16),new THREE.MeshBasicMaterial({color:0x8c7a66}));mtn.visible=false;EB.spin.add(mtn);

// ================= scene A: Solar system =================
const sunMat=new THREE.ShaderMaterial({uniforms:{map:{value:planetTex('sun')},tt:{value:0}},vertexShader:VS,fragmentShader:`uniform sampler2D map;uniform float tt;varying vec2 vUv;varying vec3 vN;varying vec3 vP;void main(){vec3 n=normalize(vN);vec3 Vd=normalize(cameraPosition-vP);float mu=max(dot(n,Vd),0.);vec3 c=texture2D(map,vUv+vec2(tt,0.)).rgb;c*=.42+.62*pow(mu,.5);c+=vec3(1.,.55,.18)*pow(1.-mu,2.5)*.4;gl_FragColor=vec4(c,1.);}`});
const sunA=new THREE.Mesh(new THREE.SphereGeometry(1,64,32),sunMat);SA.add(sunA);
const sunAGlow=new THREE.Sprite(new THREE.SpriteMaterial({map:glowT,blending:THREE.AdditiveBlending,depthWrite:false,transparent:true}));SA.add(sunAGlow);
const sunLight=new THREE.PointLight(0xffffff,1.35,0,0);SA.add(sunLight);SA.add(new THREE.AmbientLight(0x334466,.28));
const EA=makeEarth(96);const PA={};
for(const p of PL){const o={p,grp:new THREE.Group(),pos:V()};
 if(p.k==='earth'){o.body=EA.tilt;o.grp.add(EA.tilt);o.mesh=EA.mesh}
 else{const tilt=new THREE.Group();o.tilt=tilt;tilt.rotation.z=p.tilt*D2R;const m=new THREE.Mesh(new THREE.SphereGeometry(1,64,32),new THREE.MeshStandardMaterial({map:planetTex(p.k),roughness:1,metalness:0}));tilt.add(m);o.grp.add(tilt);o.mesh=m;o.spin=m;
  if(p.k==='saturn'){const rg=new THREE.RingGeometry(1.24,2.3,128,1),uv=rg.attributes.uv,pp=rg.attributes.position;for(let i=0;i<uv.count;i++){const r=Math.hypot(pp.getX(i),pp.getY(i));uv.setXY(i,(r-1.24)/1.06,.5)}
   const rc=paint(1024,4,(u,v,o)=>{const r=1.24+u*1.06;let a,c=1;if(r<1.53)a=.18+.08*Math.sin(r*90);else if(r<1.95){a=.8+.15*Math.sin(r*140)*Math.sin(r*37);c=1.06}else if(r<2.03)a=.05;else if(r<2.27){a=.6+.1*Math.sin(r*120);if(Math.abs(r-2.215)<.006)a=.06}else a=.1;o[0]=222*c;o[1]=200*c;o[2]=160*c;o[3]=clamp(a,0,1)*255});
   const ring=new THREE.Mesh(rg,new THREE.MeshBasicMaterial({map:new THREE.CanvasTexture(rc),transparent:true,side:THREE.DoubleSide,depthWrite:false}));ring.rotation.x=-Math.PI/2;tilt.add(ring)}}
 o.mesh.userData.key=p.k;SA.add(o.grp);PA[p.k]=o;o.orbit=new THREE.Line(new THREE.BufferGeometry(),lineMat(p.k==='earth'?0x6fb4ff:0x8090b0,p.k==='earth'?.6:.32));o.orbit.frustumCulled=false;SA.add(o.orbit)}
const MA={grp:new THREE.Group(),mat:moonMat()};MA.mesh=new THREE.Mesh(new THREE.SphereGeometry(1,48,24),MA.mat);MA.mesh.rotation.y=-Math.PI/2;MA.grp.add(MA.mesh);SA.add(MA.grp);
const ghosts=[0,1,2,3].map(i=>{const tilt=new THREE.Group(),spin=new THREE.Group(),mat=earthMat(),m=new THREE.Mesh(new THREE.SphereGeometry(1,64,32),mat);spin.add(m);tilt.add(spin);tilt.add(makeAxis());const g=new THREE.Group();g.add(tilt);g.scale.setScalar(3.4);SA.add(g);return{g,tilt,spin,mat,pos:V()}});
const eclPlane=new THREE.Mesh(new THREE.RingGeometry(10,75,96),new THREE.MeshBasicMaterial({color:0x3a5a8a,transparent:true,opacity:.07,side:THREE.DoubleSide,depthWrite:false}));eclPlane.rotation.x=-Math.PI/2;SA.add(eclPlane);


// ---------- extras: comet, belts, moons of planets, habitable zone, geocentric trails ----------
const HAL={a:17.834,e:.96714,I:162.26*D2R,Om:58.42,wp:58.42+111.33,tp:Date.UTC(1986,1,9),pos:V()};HAL.P=Date.UTC(2061,6,28)-HAL.tp;
function halleyXYZ(ms){const M=((((ms-HAL.tp)/HAL.P)%1)+1)%1*TAU;let E=Math.PI;for(let i=0;i<60;i++)E-=(E-HAL.e*Math.sin(E)-M)/(1-HAL.e*Math.cos(E));return kep(HAL,E)}
HAL.nuc=new THREE.Mesh(new THREE.SphereGeometry(1,12,8),new THREE.MeshBasicMaterial({color:0xeaf6ff}));
HAL.tail=new THREE.Mesh(coneGeo(.05,.22),new THREE.MeshBasicMaterial({color:0x9fd3ff,transparent:true,opacity:.32,blending:THREE.AdditiveBlending,depthWrite:false,side:THREE.DoubleSide}));
HAL.orbit=new THREE.Line(new THREE.BufferGeometry(),lineMat(0x7fb8d8,.35));HAL.orbit.frustumCulled=false;SA.add(HAL.nuc,HAL.tail,HAL.orbit);
function makeBelt(n,a0,a1,seed,col,sz){const r=rng(seed),d=[];for(let i=0;i<n;i++){const a=a0+(a1-a0)*Math.pow(r(),1.2);d.push([a,r()*TAU,(r()-.5)*.3,r()*TAU,365.25*Math.pow(a,1.5)])}
 const g=new THREE.BufferGeometry();g.setAttribute('position',new THREE.BufferAttribute(new Float32Array(n*3),3));const pts=new THREE.Points(g,new THREE.PointsMaterial({color:col,size:sz,sizeAttenuation:false,transparent:true,opacity:.7,depthWrite:false}));pts.frustumCulled=false;SA.add(pts);return{pts,d}}
const belts=[makeBelt(2500,2.1,3.3,3,0xb8a58c,1.6),makeBelt(1500,30,50,4,0x8fa6c8,1.4)];
function updBelt(b,days){const p=b.pts.geometry.attributes.position.array;for(let i=0;i<b.d.length;i++){const q=b.d[i],u=q[1]+TAU*days/q[4],a=q[0],k=dispK(a);p[i*3]=a*Math.cos(u)*k;p[i*3+1]=a*Math.sin(q[2])*Math.sin(u-q[3])*k;p[i*3+2]=-a*Math.sin(u)*k}b.pts.geometry.attributes.position.needsUpdate=true}
const hzRing=new THREE.Mesh(new THREE.RingGeometry(1,2,128),new THREE.MeshBasicMaterial({color:0x3ddc84,transparent:true,opacity:.14,side:THREE.DoubleSide,depthWrite:false}));hzRing.rotation.x=-Math.PI/2;SA.add(hzRing);
const PCOL={mercury:0xb0a898,venus:0xe8cf8a,mars:0xff7a4d,jupiter:0xe0b47a,saturn:0xe8d49a,uranus:0x9fe3ee,neptune:0x6f94ff};
const trailsA=PL.filter(p=>p.k!=='earth'&&!p.dwarf).map(p=>{const l=new THREE.Line(new THREE.BufferGeometry(),lineMat(PCOL[p.k],.6));l.frustumCulled=false;SA.add(l);return{p,l}});
let lastTrail=-1e15;
function buildTrails(ms){lastTrail=ms;for(const tr of trailsA){const pts=[];for(let i=-200;i<=200;i++){const tm=ms+i*3*864e5,e=helio(PL[2],tm),q=helio(tr.p,tm),x=q[0]-e[0],y=q[1]-e[1],z=q[2]-e[2],r=Math.hypot(x,y,z),k=dispK(r);pts.push(V().set(x*k,z*k,-y*k))}tr.l.geometry.dispose();tr.l.geometry=new THREE.BufferGeometry().setFromPoints(pts)}}
function circGeo(r,n){const p=[];for(let i=0;i<=n;i++){const a=i/n*TAU;p.push(V().set(Math.cos(a)*r,0,Math.sin(a)*r))}return new THREE.BufferGeometry().setFromPoints(p)}
const MCOL={io:0xe6d36a,europa:0xd9cdb8,ganymede:0x9c8f80,callisto:0x6e6358,titan:0xd9a54a,triton:0xcfc6c2,amalthea:0xa8584a,enceladus:0xf4f6f8,mimas:0xbdbab4,tethys:0xdcdad6,dione:0xcfcbc4,rhea:0xc6c2ba,iapetus:0x8a7a68,hyperion:0xb59a7c,phoebe:0x5e5852,miranda:0xb8b6b2,ariel:0xc9c6c0,umbriel:0x7a7672,oberon:0x9c938a,proteus:0x6c6864,nereid:0xa49e98,charon:0x9a948c};
const MCOUNT={mercury:0,venus:0,earth:1,mars:2,jupiter:115,saturn:292,uranus:29,neptune:16,pluto:5};
const MOONS=[['io','jupiter',421700,1.769,1821.6,'Io|Io|Io|Ío|Io|Іо'],['europa','jupiter',671034,3.551,1560.8,'Europa|Europa|Europa|Europa|Europe|Європа'],['ganymede','jupiter',1070412,7.155,2634.1,'Ganimedes|Ganymede|Ganymed|Ganímedes|Ganymède|Ганімед'],
 ['callisto','jupiter',1882709,16.689,2410.3,'Kallisto|Callisto|Kallisto|Calisto|Callisto|Каллісто'],['titan','saturn',1221870,15.945,2574.7,'Tytan|Titan|Titan|Titán|Titan|Титан'],['phobos','mars',9376,.3189,11.3,'Fobos|Phobos|Phobos|Fobos|Phobos|Фобос'],
 ['deimos','mars',23463,1.2624,6.2,'Deimos|Deimos|Deimos|Deimos|Déimos|Деймос'],['titania','uranus',435910,8.706,788.9,'Tytania|Titania|Titania|Titania|Titania|Титанія'],['triton','neptune',354759,-5.877,1353.4,'Tryton|Triton|Triton|Tritón|Triton|Тритон'],
 ['amalthea','jupiter',181366,.498,83.5,'Amaltea|Amalthea|Amalthea|Amaltea|Amalthée|Амальтея'],['himalia','jupiter',11461000,250.56,70,'Himalia|Himalia|Himalia|Himalia|Himalia|Гімалія'],
 ['mimas','saturn',185539,.942,198.2,'Mimas|Mimas|Mimas|Mimas|Mimas|Мімас'],['enceladus','saturn',237948,1.370,252.1,'Enceladus|Enceladus|Enceladus|Encélado|Encelade|Енцелад'],['tethys','saturn',294619,1.888,531.1,'Tetyda|Tethys|Tethys|Tetis|Téthys|Тефія'],
 ['dione','saturn',377396,2.737,561.4,'Dione|Dione|Dione|Dione|Dioné|Діона'],['rhea','saturn',527108,4.518,763.8,'Rea|Rhea|Rhea|Rea|Rhéa|Рея'],['hyperion','saturn',1481010,21.277,135,'Hyperion|Hyperion|Hyperion|Hiperión|Hypérion|Гіперіон'],
 ['iapetus','saturn',3560820,79.33,734.5,'Japet|Iapetus|Iapetus|Jápeto|Japet|Япет'],['phoebe','saturn',12947780,-550.3,106.5,'Febe|Phoebe|Phoebe|Febe|Phœbé|Феба'],
 ['miranda','uranus',129390,1.413,235.8,'Miranda|Miranda|Miranda|Miranda|Miranda|Міранда'],['ariel','uranus',190900,2.520,578.9,'Ariel|Ariel|Ariel|Ariel|Ariel|Аріель'],['umbriel','uranus',266000,4.144,584.7,'Umbriel|Umbriel|Umbriel|Umbriel|Umbriel|Умбріель'],['oberon','uranus',583520,13.463,761.4,'Oberon|Oberon|Oberon|Oberón|Obéron|Оберон'],
 ['proteus','neptune',117647,1.122,210,'Proteusz|Proteus|Proteus|Proteo|Protée|Протей'],['nereid','neptune',5513818,360.13,170,'Nereida|Nereid|Nereid|Nereida|Néréide|Нереїда'],
 ['charon','pluto',19591,6.387,606,'Charon|Charon|Charon|Caronte|Charon|Харон'],['styx','pluto',42656,20.16,5,'Styks|Styx|Styx|Estigia|Styx|Стікс'],['nix','pluto',48694,24.85,20,'Nix|Nix|Nix|Nix|Nix|Нікта'],['kerberos','pluto',57783,32.17,6,'Kerberos|Kerberos|Kerberos|Cerbero|Cerbère|Кербер'],['hydra','pluto',64738,38.2,25,'Hydra|Hydra|Hydra|Hidra|Hydre|Гідра']]
 .filter(a=>PA[a[1]])
 .map((a,i)=>{const m={k:a[0],p:a[1],a:a[2],P:a[3],r:a[4],n:a[5],ph:i*1.7,wp:V()};const o=PA[m.p];m.mesh=new THREE.Mesh(new THREE.SphereGeometry(1,20,14),new THREE.MeshStandardMaterial({color:MCOL[m.k]||0x9a8f86,roughness:1}));m.mesh.userData.key=m.k;
  m.orb=new THREE.Line(circGeo(1,128),lineMat(0xa0b0c8,.25));o.tilt.add(m.mesh,m.orb);return m});
function buildExtras(ms){const real=S.fx.realScale&&S.view!=='seasons';const pts=[];for(let i=0;i<=500;i++){const xyz=kep(HAL,i/500*TAU),r=Math.hypot(...xyz),k=dispK(r);pts.push(V().set(xyz[0]*k,xyz[2]*k,-xyz[1]*k))}HAL.orbit.geometry.dispose();HAL.orbit.geometry=new THREE.BufferGeometry().setFromPoints(pts);
 hzRing.geometry.dispose();hzRing.geometry=new THREE.RingGeometry(.95*dispK(.95),1.67*dispK(1.67),128);
 for(const m of MOONS){const Rp=PA[m.p].p.rkm,d=real?m.a/Rp:1.6+1.2*Math.sqrt(m.a/Rp);m.d=d;m.orb.scale.setScalar(d);m.mesh.scale.setScalar(real?m.r/Rp:Math.min(.5,Math.max(.06,2.5*m.r/Rp)))}}
function updExtras(ms,days,sea,real,geo){const sys=S.view==='system';
 const sh=sys&&S.fx.dwarf&&!geo;HAL.nuc.visible=HAL.tail.visible=sh;HAL.orbit.visible=sh&&S.fx.orbits;
 if(sh){const xyz=halleyXYZ(ms),r=Math.hypot(...xyz);placeA(xyz,HAL.pos);HAL.nuc.position.copy(HAL.pos);HAL.nuc.scale.setScalar(real?.02:.12);
  const La=Math.min(.6,.25/r),Ld=La*(real?400:dispK(r));HAL.tail.position.copy(HAL.pos);HAL.tail.quaternion.setFromUnitVectors(Y,tmp.copy(HAL.pos).sub(sunA.position).normalize());HAL.tail.scale.set(Ld,Ld,Ld);HAL.tail.visible=Ld>.05}
 for(const b of belts){b.pts.visible=sys&&S.fx.belt&&!geo;if(b.pts.visible)updBelt(b,days)}
 hzRing.visible=sys&&S.fx.hz&&!geo;
 for(const tr of trailsA)tr.l.visible=geo;if(geo&&Math.abs(ms-lastTrail)>15*864e5)buildTrails(ms);
 for(const m of MOONS){const v=S.fx.moons&&!sea&&PA[m.p].grp.visible;m.mesh.visible=v;m.orb.visible=v&&S.fx.orbits;if(v){const u=m.ph+TAU*days/m.P;m.mesh.position.set(Math.cos(u)*m.d,0,-Math.sin(u)*m.d)}}}


// ---------- sky planets & sky lines (observer view) ----------
const SKY=(()=>{const list=PL.filter(p=>!p.dwarf&&p.k!=='earth'),C={mercury:[.85,.8,.7,3.4],venus:[1,.97,.88,6.4],mars:[1,.55,.4,4.4],jupiter:[1,.93,.82,5.6],saturn:[1,.9,.7,4.4],uranus:[.7,.95,1,2.4],neptune:[.6,.7,1,2]};
 const g=new THREE.BufferGeometry(),col=[],siz=[];g.setAttribute('position',new THREE.BufferAttribute(new Float32Array(list.length*3),3));for(const p of list){const c=C[p.k];col.push(c[0],c[1],c[2]);siz.push(c[3])}
 g.setAttribute('color',new THREE.Float32BufferAttribute(col,3));g.setAttribute('size',new THREE.Float32BufferAttribute(siz,1));const mat=pointMat(),pts=new THREE.Points(g,mat);pts.frustumCulled=false;const grp=new THREE.Group();grp.add(pts);SB.add(grp);
 return{grp,mat,list,rel:list.map(()=>V()),g}})();
function updSky(ms,cam,dF){dF=dF||0;if(!SKY.base)SKY.base=Float32Array.from(SKY.g.attributes.color.array);const ca=SKY.g.attributes.color.array;const e=helio(PL[2],ms),a=SKY.g.attributes.position.array;SKY.list.forEach((p,i)=>{const f=p.k==='venus'?Math.max(.65,1-dF):p.k==='jupiter'?Math.max(.22,1-dF):1-dF;ca[i*3]=SKY.base[i*3]*f;ca[i*3+1]=SKY.base[i*3+1]*f;ca[i*3+2]=SKY.base[i*3+2]*f;const q=helio(p,ms);const v=SKY.rel[i].set(q[0]-e[0],q[2]-e[2],-(q[1]-e[1])).normalize().multiplyScalar(1.6e4);a[i*3]=v.x;a[i*3+1]=v.y;a[i*3+2]=v.z});SKY.g.attributes.position.needsUpdate=true;SKY.g.attributes.color.needsUpdate=true;SKY.grp.position.copy(cam.position)}
const eclLine=new THREE.Line(circGeo(1.85e4,256),lineMat(0xffc247,.55));eclLine.frustumCulled=false;SB.add(eclLine);
const equLine=new THREE.Line(circGeo(1.85e4,256),lineMat(0x6fb4ff,.5));equLine.frustumCulled=false;starsB.grp.add(equLine);

// ================= labels =================
let PROJ=null;const LB=[],lbRoot=$('#labels');
function addLabel(sk,cls,txt,pos,opt={}){const el=document.createElement('div');el.className='lb '+cls;lbRoot.appendChild(el);const o={sk,el,txt,pos,occ:opt.occ,vis:opt.vis||(()=>1),shown:true};
 if(opt.click){el.classList.add('btn');el.addEventListener('click',opt.click)}LB.push(o);return o}
function occluded(c,p){const dx=p.x-c.x,dy=p.y-c.y,dz=p.z-c.z,len=Math.hypot(dx,dy,dz),ux=dx/len,uy=dy/len,uz=dz/len,b=c.x*ux+c.y*uy+c.z*uz,cc=c.x*c.x+c.y*c.y+c.z*c.z-1,disc=b*b-cc;if(disc<0)return false;const t0=-b-Math.sqrt(disc);return t0>1e-6&&t0<len-2e-3}
const _lv=V();
const _lv2=V();
function updLabels(cam,sk,W,H){const P=PROJ&&S.fish!=='off'&&((sk==='B'&&S.view==='observer')||(sk==='P'&&S.view==='planet'))?PROJ:null;for(const o of LB){let show=S.fx.labels&&o.sk===sk&&o.vis();if(show){o.pos(_lv);if(o.occ&&occluded(cam.position,_lv))show=false;else if(P){_lv2.copy(_lv).sub(P.pos).normalize();const al=Math.asin(clamp(_lv2.dot(P.up),-1,1)),az=Math.atan2(_lv2.dot(P.east),_lv2.dot(P.north));let x=0,y=0;
  if(S.fish==='pano'){if(al<-.34)show=false;else{const da=n180(az*R2D-(S.view==='planet'?S.paz:S.az));x=(.5+da/360)*W;y=(1-(al+.35)/(Math.PI/2+.35))*H}}else{if(al<-.01)show=false;else{const r=(1-al/(Math.PI/2))*.96,m=Math.min(W,H);x=W/2-Math.sin(az)*r*m/2;y=H/2-Math.cos(az)*r*m/2}}
  if(show)o.el.style.transform=`translate(${x.toFixed(1)}px,${y.toFixed(1)}px)`}else{_lv.project(cam);if(_lv.z>1||_lv.z<-1||Math.abs(_lv.x)>1.05||Math.abs(_lv.y)>1.05)show=false;else o.el.style.transform=`translate(${((_lv.x+1)/2*W).toFixed(1)}px,${((1-_lv.y)/2*H).toFixed(1)}px)`}}
 if(o.shown!==show){o.el.style.display=show?'':'none';o.shown=show}}}
function relabel(){for(const o of LB){if(o.span)o.span.textContent=o.txt();else o.el.textContent=o.txt()}}
const isSys=()=>S.view==='system',isSea=()=>S.view==='seasons',isB=()=>S.view==='earth'||S.view==='observer';
addLabel('A','pl',()=>t('sun'),v=>v.copy(sunA.position),{vis:isSys,click:()=>focusA('sun')});
for(const p of PL)addLabel('A','pl',()=>t(p.k),v=>v.copy(PA[p.k].pos),{vis:()=>(isSys()&&(!p.dwarf||S.fx.dwarf))||(isSea()&&p.k==='earth'),click:()=>focusA(p.k)});
addLabel('A','',()=>t('moon'),v=>v.copy(MA.grp.position),{vis:()=>isSys()&&camA.position.distanceTo(PA.earth.pos)<40});
ghosts.forEach((g,i)=>addLabel('A','ghost',()=>t(['eqMar','solJun','eqSep','solDec'][i]),v=>v.copy(g.pos).add(_up.set(0,4.6,0)),{vis:isSea}));
const _up=V();
addLabel('A','ghost nodot',()=>t('axisLbl'),v=>{v.set(0,1.95,0);EA.tilt.localToWorld(v)},{vis:isSea});
addLabel('B','pl',()=>t('moon'),v=>v.copy(MB.grp.position),{occ:1,vis:()=>S.view==='earth'});
for(const m of MOONS)addLabel('A','',()=>pick(m.n),v=>m.mesh.getWorldPosition(v),{vis:()=>isSys()&&S.fx.moons&&PA[m.p].grp.visible&&camA.position.distanceTo(PA[m.p].pos)<PA[m.p].rad*45,click:()=>focusA(m.k)});
addLabel('A','pl',()=>t('halley'),v=>v.copy(HAL.pos),{vis:()=>isSys()&&S.fx.dwarf&&!S.fx.geo,click:()=>focusA('halley')});
addLabel('B','pl',()=>t('sun'),v=>v.copy(sunSpr.position),{occ:1,vis:()=>S.view==='earth'});
for(const c of CITIES)addLabel('B','city',()=>pick(c.n),v=>{ll2v(c.lat,c.lon,1.004,v);EB.spin.localToWorld(v)},{occ:1,vis:()=>S.fx.cities&&S.view==='earth'&&c.id!==S.place});
const pinLb=addLabel('B','pin',()=>placeName(),v=>{ll2v(S.lat,S.lon,1.03,v);EB.spin.localToWorld(v)},{occ:1,vis:()=>S.view==='earth'&&!!S.pinOn,click:()=>removeMarker()});
function removeMarker(){setPin(0)}
S.marks=[];S.mlOn=0;
function setPin(on){S.pinOn=on?1:0;pinUI()}
function pinUI(){const b=$('#bPin');if(!b)return;const any=S.pinOn||S.mlOn;b.classList.toggle('on',!!any);b.textContent=(any?'📍 ':'○ ')+t('marker')+' ▾';$('#pinChk').checked=!!S.pinOn;$('#mlChk').checked=!!S.mlOn;
 const L=S.marks;let tot=0;$('#mlList').innerHTML=L.map((m,i)=>{const d=i?gcKm(L[i-1],m):0;tot+=d;return`<div class="mr"><span><b>${i+1}.</b> ${nf(m.lat,3)}°, ${nf(m.lon,3)}°${i?` · ${nf(d,0)} km`:''}</span><button data-mdel="${i}" aria-label="${esc(t('linkDel'))}">✕</button></div>`}).join('')+(L.length>1?`<div class="tot">${esc(t('mlTotal'))}: ${nf(tot,0)} km</div>`:'');mlDirty=true}
function gcKm(a,b){const p1=a.lat*D2R,p2=b.lat*D2R,dl=(b.lon-a.lon)*D2R;return 2*6371*Math.asin(Math.sqrt(Math.sin((p2-p1)/2)**2+Math.cos(p1)*Math.cos(p2)*Math.sin(dl/2)**2))}
const MLMAX=20,mlG=new THREE.Group();EB.spin.add(mlG);const mlPins=[],mlLegs=[];let mlDirty=true;
for(let i=0;i<MLMAX;i++){const m=new THREE.Mesh(new THREE.ConeGeometry(.01,.042,10),new THREE.MeshBasicMaterial({color:0xff9f1a}));m.visible=false;mlG.add(m);mlPins.push(m);
 const l=new THREE.Line(new THREE.BufferGeometry().setFromPoints(Array.from({length:65},()=>V())),lineMat(0xffb547,.95));l.frustumCulled=false;l.visible=false;mlG.add(l);const o={l,mid:V(),txt:''};mlLegs.push(o)}
function updMarks(){mlG.visible=!!S.mlOn&&S.view==='earth';if(!mlDirty)return;mlDirty=false;const L=S.marks;
 mlPins.forEach((m,i)=>{const k=L[i];m.visible=!!k;if(!k)return;ll2v(k.lat,k.lon,1.02,m.position);m.quaternion.setFromUnitVectors(Y,tmp.copy(m.position).normalize().negate())});
 mlLegs.forEach((o,i)=>{const A=L[i],B=L[i+1];o.l.visible=!!(A&&B);if(!o.l.visible)return;const a=ll2v(A.lat,A.lon,1,V()),b=ll2v(B.lat,B.lon,1,V()),om=Math.acos(clamp(a.dot(b),-1,1)),pa=o.l.geometry.attributes.position;
  for(let j=0;j<=64;j++){const f=j/64,s1=om<1e-6?1-f:Math.sin((1-f)*om)/Math.sin(om),s2=om<1e-6?f:Math.sin(f*om)/Math.sin(om);tmp.copy(a).multiplyScalar(s1).addScaledVector(b,s2).normalize().multiplyScalar(1.004+.06*Math.sin(f*Math.PI)*Math.min(1,om));pa.setXYZ(j,tmp.x,tmp.y,tmp.z)}pa.needsUpdate=true;
  o.mid.copy(a).add(b).normalize().multiplyScalar(1.004+.06*Math.min(1,om));if(om>3.1)o.mid.set(0,1.06,0);o.txt=`${nf(gcKm(A,B),0)} km`})}
for(let i=0;i<MLMAX;i++){addLabel('B','pin nodot',()=>String(i+1),v=>{const k=S.marks[i];ll2v(k.lat,k.lon,1.03,v);EB.spin.localToWorld(v)},{occ:1,vis:()=>S.view==='earth'&&!!S.mlOn&&!!S.marks[i]});
 const o=mlLegs[i];o.lb=addLabel('B','sight nodot',()=>o.txt,v=>v.copy(o.mid).applyMatrix4(EB.spin.matrixWorld),{occ:1,vis:()=>S.view==='earth'&&!!S.mlOn&&o.l.visible})}
for(const s of SATS)if(s.lbl)addLabel('B','sat',()=>s.g==='gps'?'GPS':s.g==='gal'?'Galileo':s.n,v=>{v.copy(s.pos);EB.tilt.localToWorld(v)},{occ:1,vis:()=>S.fx.sats&&!!S.satOn[s.g]&&isB()});
const STL=[['Polaris','Polaris|Polaris|Polarstern|Polaris|Polaire|Полярна'],['Megrez','Wielki Wóz|Big Dipper|Großer Wagen|Osa Mayor (Carro)|Grande Ourse|Великий Віз'],['Alnilam','Orion|Orion|Orion|Orión|Orion|Оріон'],
 ['Gacrux','Krzyż Południa|Southern Cross|Kreuz des Südens|Cruz del Sur|Croix du Sud|Південний Хрест'],['Sirius','Syriusz|Sirius|Sirius|Sirio|Sirius|Сіріус'],['AlphaCen','α Centauri|α Centauri|α Centauri|α Centauri|α Centauri|α Центавра']];
for(const[s,n]of STL){const b=BRIGHT.find(x=>x[0]===s);addLabel('B','star',()=>pick(n),v=>{starV(b[1],b[2],starsB.rad,v);starsB.grp.localToWorld(v)},{vis:()=>S.view==='observer'&&S.fx.stars&&starsB.mat.uniforms.op.value>.25})}
const DIRS=[[0,'cN'],[45,'cNE'],[90,'cE'],[135,'cSE'],[180,'cS'],[225,'cSW'],[270,'cW'],[315,'cNW']];
const OBS={pos:V(),up:V(),east:V(),north:V()};
for(const[az,k]of DIRS)addLabel('B','dir',()=>t(k),v=>v.copy(OBS.north).multiplyScalar(Math.cos(az*D2R)).addScaledVector(OBS.east,Math.sin(az*D2R)).addScaledVector(OBS.up,-.0015).multiplyScalar(.05).add(OBS.pos),{vis:()=>S.view==='observer'});
addLabel('B','pl',()=>t('sun'),v=>v.copy(sunSpr.position),{occ:1,vis:()=>S.view==='observer'});
SKY.list.forEach((p,i)=>addLabel('B','',()=>t(p.k),v=>v.copy(SKY.rel[i]).add(SKY.grp.position),{occ:1,vis:()=>S.view==='observer'&&S.fx.skyPl&&SKY.mat.uniforms.op.value>.25}));
addLabel('B','pl',()=>t('moon'),v=>v.copy(MB.grp.position),{occ:1,vis:()=>S.view==='observer'});

// ================= simulation update =================
const sunDirB=V(),moonReal=V(),tmp=V(),tmp2=V(),qq=new THREE.Quaternion(),Y=V().set(0,1,0);
let lastOrbitMs=-1e15,lastOrbitKey='';
let ST={};// shared current state
function updB(ms){const s=sunEcl(ms);ecl2v(s.lam,0,1,sunDirB);const sunD=s.R*AU/RE;
 EB.tilt.rotation.x=-s.eps*D2R;const g=gmst(ms);EB.spin.rotation.y=g*D2R;EB.clouds.rotation.y=(ms/864e5*2.2)%TAU;
 const m=moonState(ms);ecl2v(m.lam,m.bet,m.km/RE,moonReal);const md=S.fx.realMoon||S.view==='observer'?1:1/3;
 MB.grp.position.copy(moonReal).multiplyScalar(md);MB.grp.lookAt(0,0,0);
 EB.mat.uniforms.sunDir.value.copy(sunDirB);EB.mat.uniforms.moonRel.value.copy(moonReal);EB.mat.uniforms.sunD.value=sunD;EB.mat.uniforms.ecl.value=1;
 EB.cm.uniforms.sunDir.value.copy(sunDirB);EB.am.uniforms.sunDir.value.copy(sunDirB);
 const u=MB.mat.uniforms;u.sunDir.value.copy(sunDirB);u.rc.value.copy(moonReal);u.dc.value.copy(MB.grp.position);u.k.value=1;u.sunD.value=sunD;u.ecl.value=1;u.bk.value=RMOON*.03;
 sunSpr.position.copy(sunDirB).multiplyScalar(3000);const ang=RSUN/sunD;sunSpr.scale.setScalar(3000*2*ang/.72);
 sunGlow.position.copy(sunSpr.position);sunGlow.scale.setScalar(S.view==='observer'?260:520);
 // cones
 qq.setFromUnitVectors(Y,tmp.copy(sunDirB).negate());cones.quaternion.identity();
 const Le=sunD/(RSUN-1);eUmb.quaternion.copy(qq);eUmb.scale.set(1,Le,1);eUmb.position.set(0,0,0);
 ePen.quaternion.copy(qq);ePen.scale.set(1,90,1);
 const dm=tmp2.copy(sunDirB).multiplyScalar(sunD).sub(moonReal).length(),Lm=RMOON*dm/(RSUN-RMOON);
 mUmb.quaternion.copy(qq);mUmb.position.copy(MB.grp.position);mUmb.scale.set(RMOON,Lm,RMOON);
 mPen.quaternion.copy(qq);mPen.position.copy(MB.grp.position);
 rays.quaternion.setFromUnitVectors(tmp.set(0,0,1),sunDirB);
 // moon orbit path
 const key=[S.manual,S.incl,S.fx.realMoon,S.view==='observer'].join();if(Math.abs(ms-lastOrbitMs)>864e5*.5||key!==lastOrbitKey){lastOrbitMs=ms;lastOrbitKey=key;const pts=[];
  for(let i=0;i<=200;i++){let p;if(S.manual){const lam=s.lam+i*1.8;p=ecl2v(lam,S.incl?5.145*Math.sin((lam-m.node)*D2R):0,384400/RE*md,V())}else{const mm=moonEcl(ms+(i/200-.5)*27.32*864e5);p=ecl2v(mm.lam,S.incl?mm.bet:0,mm.km/RE*md,V())}pts.push(p)}
  moonOrbit.geometry.dispose();moonOrbit.geometry=new THREE.BufferGeometry().setFromPoints(pts);
  const nd=ecl2v(m.node,0,66*md,V());nodeLine.geometry.dispose();nodeLine.geometry=new THREE.BufferGeometry().setFromPoints([nd.clone().negate(),nd]);nodeLine.computeLineDistances();nodeLine.material.dashSize=nodeLine.material.gapSize=md*1.5}
 // satellites
 const sec=dJ(ms)*86400,Z=_sz;for(const s of SATS){const u=s.geo?(g+s.lon)*D2R:s.ph+TAU*(sec%s.P)/s.P;satEq(s,u,1+s.alt/RE,s.pos);s.dot.position.copy(s.pos);_sq.copy(s.pos).normalize().negate();s.dot.quaternion.setFromUnitVectors(Z,_sq);const on=!!S.satOn[s.g];s.dot.visible=on;if(s.line)s.line.visible=s.geo?SATS.some(x=>x.geo&&S.satOn[x.g]):on}
 ST={s,m,sunD,g,ms,elong:n360(m.lam-s.lam)}}
const ghostDates=()=>{const y=new Date(S.ms).getUTCFullYear();return[Date.UTC(y,2,20,12),Date.UTC(y,5,21,12),Date.UTC(y,8,22,12),Date.UTC(y,11,21,12)]};
let layoutKey='';
function dispK(r){return S.view==='seasons'?60/r:S.fx.realScale?400:30*Math.pow(r,.6)/r}
function buildOrbits(ms){for(const p of PL){const q=elems(p,ms),pts=[];for(let i=0;i<=256;i++){const xyz=kep(q,i/256*TAU),r=Math.hypot(...xyz),k=dispK(r);pts.push(V().set(xyz[0]*k,xyz[2]*k,-xyz[1]*k))}const o=PA[p.k].orbit;o.geometry.dispose();o.geometry=new THREE.BufferGeometry().setFromPoints(pts)}}
const EH=[0,0,0];const GEO=()=>!!S.fx.geo&&S.view==='system';
function placeA(xyz,out){let x=xyz[0],y=xyz[1],z=xyz[2];if(GEO()){x-=EH[0];y-=EH[1];z-=EH[2]}const r=Math.hypot(x,y,z),k=r>1e-9?dispK(r):0;return out.set(x*k,z*k,-y*k)}
function updA(ms){const sea=S.view==='seasons',real=S.fx.realScale&&!sea,geo=GEO();const eh=helio(PL[2],ms);EH[0]=eh[0];EH[1]=eh[1];EH[2]=eh[2];
 const key=S.view+real+geo;if(key!==layoutKey){layoutKey=key;buildOrbits(ms);buildExtras(ms);lastTrail=-1e15;resetCamA()}
 const s=sunEcl(ms),hrs=dJ(ms)*24,days=dJ(ms);
 const sunR=sea?8:real?400*695700/AU:7;sunA.scale.setScalar(sunR);placeA([0,0,0],sunA.position);sunAGlow.position.copy(sunA.position);sunLight.position.copy(sunA.position);sunAGlow.scale.setScalar(sea?60:real?40:70);
 for(const p of PL){const o=PA[p.k];placeA(helio(p,ms),o.pos);o.grp.position.copy(o.pos);
  const rad=(sea?5:real?400*p.rkm/AU:1.1*Math.sqrt(p.rkm/6371)*(p.dwarf?1.6:1))*(sea?1:S.pmag||1);o.grp.scale.setScalar(rad);o.rad=rad;const show=(!sea||p.k==='earth')&&(!p.dwarf||!!S.fx.dwarf);o.grp.visible=show;o.orbit.visible=show&&!!S.fx.orbits&&!geo;
  if(o.spin)o.spin.rotation.y=(hrs/p.rot*TAU)%TAU}
 const ep=PA.earth.pos;EA.tilt.rotation.x=-s.eps*D2R;EA.spin.rotation.y=gmst(ms)*D2R;tmp.copy(sunA.position).sub(ep).normalize();
 EA.mat.uniforms.sunDir.value.copy(tmp);EA.cm.uniforms.sunDir.value.copy(tmp);EA.am.uniforms.sunDir.value.copy(tmp);EA.mat.uniforms.ecl.value=0;
 EA.atmo.visible=!!S.fx.atmo;EA.clouds.visible=!!S.fx.clouds;EA.axis.visible=!!S.fx.axis||sea;EA.grid.visible=!!S.fx.grid||sea;
 const m=moonState(ms);ecl2v(m.lam,m.bet,1,tmp2);const mr=real?400*m.km/AU:3.2*PA.earth.rad;MA.grp.position.copy(ep).addScaledVector(tmp2,mr);MA.grp.scale.setScalar(real?400*1737/AU:.3);MA.grp.visible=!sea;MA.grp.lookAt(ep);
 MA.mat.uniforms.sunDir.value.copy(sunA.position).sub(MA.grp.position).normalize();MA.mat.uniforms.ecl.value=0;MA.mat.uniforms.bk.value=MA.grp.scale.x*.03;sunMat.uniforms.tt.value=(ms/864e5/25.4)%1;
 const gd=ghostDates();ghosts.forEach((g,i)=>{g.g.visible=sea;if(!sea)return;const xyz=helio(PL[2],gd[i]),r=Math.hypot(...xyz);g.pos.set(xyz[0]*60/r,xyz[2]*60/r,-xyz[1]*60/r);g.g.position.copy(g.pos);g.tilt.rotation.x=-s.eps*D2R;g.spin.rotation.y=gmst(gd[i])*D2R;g.mat.uniforms.sunDir.value.copy(g.pos).negate().normalize()});
 eclPlane.visible=sea;updExtras(ms,days,sea,real,geo);updSight(ms);
 const f=S.focus&&!sea?focusObj(S.focus):null;if(f){if(followPrev){tmp.copy(f.pos).sub(followPrev);camA.position.add(tmp);ctlA.target.add(tmp)}followPrev=f.pos.clone()}else followPrev=null}
let followPrev=null;
function resetCamA(){followPrev=null;S.focus=null;if(S.view==='seasons'){camA.position.set(20,70,125)}else if(S.fx.realScale){camA.position.set(0,2500,5200)}else if(GEO()){camA.position.set(0,190,170)}else{camA.position.set(0,150,270)}ctlA.target.set(0,0,0)}
function standOn(k,pt){if(k==='earth'){const p=EA.spin.worldToLocal(pt.clone()).normalize();S.lat=Math.asin(clamp(p.y,-1,1))*R2D;S.lon=Math.atan2(-p.z,p.x)*R2D;S.place='custom';S.az=180;S.alt=8;npKey='';riseCache='';goView('observer');toast(t('standHere')+' '+t('earth')+' · '+llTxt(S.lat,S.lon));return}
 const c=k==='moon'?MA.grp.position:PA[k].pos,n=pt.clone().sub(c).normalize(),P=poleVec(k,V()),lat=Math.asin(clamp(n.dot(P),-1,1))*R2D,np=n.clone().addScaledVector(P,-n.dot(P)).normalize();
 let ref=k==='moon'?PA.earth.pos.clone().sub(c).normalize():sunA.position.clone().sub(c).normalize();const Se=ref.addScaledVector(P,-ref.dot(P)).normalize(),H=Math.atan2(V().crossVectors(Se,np).dot(P),Se.dot(np))*R2D;
 S.pk=k;S.plat=Math.round(lat);if(k==='moon')S.plon=Math.round(n180(H));else S.ptime=((12+Math.sign(pRot(k))*H/15)%24+24)%24;S.paz=180;S.palt=10;goView('planet');toast(t('standHere')+' '+t(k)+' · '+nf(lat,1)+'°'+(k==='moon'?'':' · '+fHM(S.ptime)))}
function focusObj(k){if(k==='sun')return{pos:sunA.position,rad:sunA.scale.x};if(PA[k])return{pos:PA[k].pos,rad:PA[k].rad};if(k==='halley')return{pos:HAL.pos,rad:1.2};
 const m=MOONS.find(x=>x.k===k);if(m){m.mesh.getWorldPosition(m.wp);return{pos:m.wp,rad:Math.max(.08,m.mesh.scale.x*PA[m.p].rad)}}return null}
function focusA(k){if(S.view!=='system')return;const f=focusObj(k);if(!f)return;S.focus=k;followPrev=null;const p=f.pos.clone(),r=f.rad;
 const dir=camA.position.clone().sub(p).normalize();if(dir.y<.15)dir.y=.25;dir.normalize();const dist=r*(k==='saturn'?9:6)+.05;
 ANIMS=ANIMS.filter(a=>!a.cam);const p0=camA.position.clone(),t0=ctlA.target.clone(),_p=V();ANIMS.push({cam:1,k:0,dur:RM?0:1.6,fn:e=>{const fp=f.pos;_p.copy(fp).addScaledVector(dir,dist);camA.position.lerpVectors(p0,_p,e);ctlA.target.lerpVectors(t0,fp,e);followPrev=fp.clone()}});renderChips()}

// ---------- observer ----------
function placeLocal(lat,lon,r,v){return ll2v(lat,lon,r,v)}
function trackSky(){const tr=S.track;if(!tr)return;const a=tr.k?altOf(tr.k,S.ms,S.lat,S.lon):altAz(tr.ra*15,tr.dec,S.lat,S.lon,S.ms);S.az=a.az;S.alt=clamp(a.alt,-5,85)}
function trackP(){const tr=S.ptrack;if(!tr)return;if(tr.k){const pb=PB.find(b=>b.k===tr.k);if(pb)pLook(pb.dir)}else pLookRaDec(tr.ra,tr.dec)}
function updObserver(){trackSky();EB.tilt.updateMatrixWorld(true);const lat=S.lat,lon=S.lon;
 OBS.pos.copy(ll2v(lat,lon,1+S.h,V()));EB.spin.localToWorld(OBS.pos);
 OBS.up.copy(ll2v(lat,lon,1,V())).transformDirection(EB.spin.matrixWorld);
 OBS.east.set(-Math.sin(lon*D2R),0,-Math.cos(lon*D2R)).transformDirection(EB.spin.matrixWorld);OBS.north.crossVectors(OBS.up,OBS.east).normalize();
 const a=S.az*D2R,e=S.alt*D2R,d=V().copy(OBS.north).multiplyScalar(Math.cos(e)*Math.cos(a)).addScaledVector(OBS.east,Math.cos(e)*Math.sin(a)).addScaledVector(OBS.up,Math.sin(e));
 camO.position.copy(OBS.pos);camO.up.copy(OBS.up);camO.lookAt(tmp.copy(OBS.pos).add(d))}

// ---------- cannon ----------
function fire(){EB.tilt.updateMatrixWorld(true);const up=ll2v(S.lat,S.lon,1,V()).transformDirection(EB.spin.matrixWorld),east=V().set(-Math.sin(S.lon*D2R),0,-Math.cos(S.lon*D2R)).transformDirection(EB.spin.matrixWorld);
 const h=130;CN.p.copy(up).multiplyScalar(RE+h);CN.v.copy(east).multiplyScalar(S.v0);CN.on=true;CN.n=0;CN.t=0;CN.acc=0;ball.visible=true;mtn.visible=true;mtn.position.copy(ll2v(S.lat,S.lon,1.01,V()));mtn.quaternion.setFromUnitVectors(Y,ll2v(S.lat,S.lon,1,V()));
 const r=RE+h,v=S.v0,E=v*v/2-MU/r;let txt;
 if(E>=0)txt=t('cEscape');else{const a=-MU/(2*E),hh=r*v,e=Math.sqrt(Math.max(0,1+2*E*hh*hh/(MU*MU))),rp=a*(1-e),ra=a*(1+e);
  if(rp<RE){const ang=v<.01?0:null;txt=t('cFall')}else txt=`${t('cOrbit')}: ${t('perigee')} ${nf(rp-RE)} km, ${t('apogee')} ${nf(ra-RE)} km, ${t('period')} ${fDur(TAU*Math.sqrt(a*a*a/MU))}`}
 CN.status=txt;$('#cannonOut').textContent=txt;if(S.view!=='earth')goView('earth',true);
 const target=V(),cp=up.clone().multiplyScalar(S.v0>10?14:S.v0>8?7:4).addScaledVector(east,-1.5);camTo(camB,ctlB,cp,target,1.5)}
function stepCannon(dt){if(!CN.on)return;let rem=dt*CN.warp;const a=V();
 while(rem>0){const h=Math.min(2,rem);rem-=h;const r=CN.p.length();a.copy(CN.p).multiplyScalar(-MU/(r*r*r));CN.v.addScaledVector(a,h*.5);CN.p.addScaledVector(CN.v,h);const r2=CN.p.length();a.copy(CN.p).multiplyScalar(-MU/(r2*r2*r2));CN.v.addScaledVector(a,h*.5);CN.t+=h;CN.acc+=h;
  if(CN.acc>=20&&CN.n<CN.max){CN.acc=0;trailPos.set([CN.p.x/RE,CN.p.y/RE,CN.p.z/RE],CN.n*3);CN.n++}
  if(r2<RE){CN.on=false;CN.p.setLength(RE);break}if(r2>RE*120||CN.t>8*86400){CN.on=false;break}}
 trail.geometry.attributes.position.needsUpdate=true;trail.geometry.setDrawRange(0,CN.n);ball.position.copy(CN.p).divideScalar(RE);
 $('#cannonOut').textContent=`${CN.status} · ${t('cAlt')} ${nf(CN.p.length()-RE)} km · ${t('cSpeed')} ${nf(CN.v.length(),2)} km/s · ${fDur(CN.t)}`}

// ================= camera animations =================
let ANIMS=[];const RM=matchMedia('(prefers-reduced-motion: reduce)').matches;
function anim(dur,fn,done){ANIMS.push({k:0,dur:RM?0:dur,fn,done})}
const ease=k=>k<.5?4*k*k*k:1-Math.pow(-2*k+2,3)/2;
S.bFocus='earth';let bPrev=null;
function focusB(k){S.bFocus=k;const tg=k==='moon'?MB.grp.position.clone():V(),dir=camB.position.clone().sub(ctlB.target).normalize(),d=k==='moon'?RMOON*7:3.4;camTo(camB,ctlB,tg.clone().addScaledVector(dir,d),tg,1.4);S.bFocus=k;bPrev=null;renderChips()}
function followB(){if(S.view!=='earth'||S.bFocus!=='moon'||ANIMS.some(a=>a.cam)){bPrev=null;return}const m=MB.grp.position;if(bPrev){const dx=m.x-bPrev.x,dy=m.y-bPrev.y,dz=m.z-bPrev.z;camB.position.x+=dx;camB.position.y+=dy;camB.position.z+=dz;ctlB.target.x+=dx;ctlB.target.y+=dy;ctlB.target.z+=dz}bPrev=m.clone()}
function camTo(cam,ctl,pos,tgt,dur=2){if(cam===camB)S.bFocus='earth';ANIMS=ANIMS.filter(a=>!a.cam);const p0=cam.position.clone(),t0=ctl.target.clone();const a={cam:1,k:0,dur:RM?0:dur,fn:e=>{cam.position.lerpVectors(p0,pos,e);ctl.target.lerpVectors(t0,tgt,e)}};ANIMS.push(a)}
function stepAnims(dt){for(const a of ANIMS){a.k=a.dur?Math.min(1,a.k+dt/a.dur):1;a.fn(ease(a.k));if(a.k>=1&&a.done)a.done()}ANIMS=ANIMS.filter(a=>a.k<1)}

// ================= views =================
function goView(v,keepSpeed){const prev=S.view;S.view=v;$$('#views button').forEach(b=>b.setAttribute('aria-pressed',b.dataset.view===v));
 ctlA.enabled=v==='system'||v==='seasons';ctlB.enabled=v==='earth';
 if(!keepSpeed){S.sk=10+({system:7,earth:3,seasons:7,observer:3,planet:4})[v];S.playing=true}
 if((v==='system'||v==='seasons')&&prev!==v)layoutKey='';
 if(v==='system'||v==='seasons')updA(S.ms);$('#hud').hidden=v!=='planet';$('#look').hidden=v!=='observer'&&v!=='planet';renderChips();updTime();try{history.replaceState(null,'','#'+v)}catch(e){}}
$$('#views button').forEach(b=>b.onclick=()=>{if(CAP)closeCap();goView(b.dataset.view)});
function renderChips(){const c=$('#chips');let h='';
 if(S.view==='system'){h=['sun',...PL.filter(p=>!p.dwarf||S.fx.dwarf).map(p=>p.k),...(S.fx.dwarf&&!S.fx.geo?['halley']:[])].map(k=>`<button class="chip" data-focus="${k}" aria-pressed="${S.focus===k}">${esc(t(k))}</button>`).join('')+`<button class="chip" id="coordBtn">⌖ ${esc(t('coords'))}</button><span class="hint">${esc(t('hintSystem'))}</span>`}
 else if(S.view==='planet')h=planetChips()+fishChip();
 else if(S.view==='earth'||S.view==='observer'){h=`<label class="chip"><span class="sr">${esc(t('place'))}</span><select id="placeSel">${S.place==='custom'?`<option value="custom" selected>${esc(t('myPlace'))}</option>`:''}${CITIES.map(c=>`<option value="${c.id}" ${c.id===S.place?'selected':''}>${esc(pick(c.n))}</option>`).join('')}</select></label><button class="chip" id="coordBtn">⌖ ${esc(t('coords'))}</button>${S.view==='observer'?fishChip():''}${S.view==='earth'?['earth','moon'].map(k=>`<button class="chip bfoc" data-bf="${k}" aria-pressed="${S.bFocus===k}">⌖ ${esc(t(k))}</button>`).join(''):''}${S.view==='earth'?['rays','cones','grav'].map(k=>`<button class="chip offChip" data-off="${k}" title="${esc(t('fx_'+k))}" aria-pressed="${!!S.fx[k]}">${S.fx[k]?'✓':'○'} ${esc(t('chip_'+k))}</button>`).join(''):''}<span class="hint">${esc(t(S.view==='earth'?'hintEarth':'hintObs'))}</span>`}
 else h=`<span class="hint">${esc(t('hintSeasons'))}</span>`;c.innerHTML=`<button class="chip" id="viBtn" aria-pressed="${!$('#vinfo').hidden}">? ${esc(t('whatSee'))}</button>`+h;$('#vinfo').textContent=t('vi_'+S.view);$('#viBtn').onclick=()=>{const b=$('#vinfo');b.hidden=!b.hidden;$('#viBtn').setAttribute('aria-pressed',!b.hidden)};
 $$('#chips .bfoc').forEach(b=>b.onclick=()=>focusB(b.dataset.bf));$$('#chips .offChip').forEach(b=>b.onclick=()=>{const k=b.dataset.off;S.fx[k]=S.fx[k]?0:1;syncFx();renderChips()});const ps=$('#placeSel');if(ps)ps.addEventListener('change',()=>setPlace(ps.value,true));bindPlanetChips();bindFish()}
function setPlace(id,fly){const c=city(id);if(c){S.place=id;S.lat=c.lat;S.lon=c.lon}npKey='';renderChips();riseCache='';
 if(fly&&S.view==='earth'){EB.tilt.updateMatrixWorld(true);const p=ll2v(S.lat,S.lon,1,V());EB.spin.localToWorld(p);const d=Math.max(2.2,camB.position.length());camTo(camB,ctlB,p.multiplyScalar(d),V(),1.4)}}

// ================= time UI =================
const bPlay=$('#bPlay');
function updTime(){bPlay.textContent=S.playing?'❚❚':'▶';bPlay.setAttribute('aria-label',t(S.playing?'pause':'play'));const sp=speed(),u=SPU[Math.abs(S.sk<10?9-S.sk:S.sk-10)];$('#speed').textContent=(sp<0?'−':'')+u[0]+' '+t(u[1])+'/s'}
bPlay.onclick=()=>{S.playing=!S.playing;updTime()};$('#bFast').onclick=()=>{S.sk=Math.min(19,S.sk+1);S.playing=true;updTime()};$('#bSlow').onclick=()=>{S.sk=Math.max(0,S.sk-1);updTime()};
$('#bPin').onclick=e=>{e.stopPropagation();const p=$('#pinPanel');p.hidden=!p.hidden;$('#bPin').setAttribute('aria-expanded',!p.hidden)};
document.addEventListener('click',e=>{const p=$('#pinPanel');if(!p.hidden&&!e.target.closest('#pinWrap')){p.hidden=true;$('#bPin').setAttribute('aria-expanded','false')}});
$('#pinChk').onchange=e=>{setPin(e.target.checked);if(e.target.checked&&S.view!=='earth')goView('earth',true)};
$('#mlChk').onchange=e=>{S.mlOn=e.target.checked?1:0;pinUI();if(S.mlOn){if(S.view!=='earth')goView('earth',true);toast(t('mlHint'))}};
$('#mlList').addEventListener('click',e=>{const b=e.target.closest('[data-mdel]');if(!b)return;e.stopPropagation();S.marks.splice(+b.dataset.mdel,1);pinUI()});
$('#mlClear').onclick=e=>{e.stopPropagation();S.marks=[];pinUI()};
$('#bNow').onclick=()=>{S.ms=Date.now();S.sk=10;S.playing=true;updTime()};
const dt=$('#dt');dt.addEventListener('change',()=>{const v=new Date(dt.value).getTime();if(isFinite(v)){S.ms=v;S.playing=false;updTime()}});
const pad=n=>String(n).padStart(2,'0');
function setDtInput(){if(document.activeElement===dt)return;const d=new Date(S.ms);dt.value=`${d.getFullYear()}-${pad(d.getMonth()+1)}-${pad(d.getDate())}T${pad(d.getHours())}:${pad(d.getMinutes())}:${pad(d.getSeconds())}`}

// ================= panel UI =================
$$('.tabs button').forEach(b=>b.onclick=()=>openTab(b.dataset.tab));
const tabsEl=$('.tabs');function tabArrows(){const l=tabsEl.scrollLeft,m=tabsEl.scrollWidth-tabsEl.clientWidth;$('#tabL').hidden=l<4;$('#tabR').hidden=l>m-4}
tabsEl.addEventListener('scroll',tabArrows,{passive:true});new ResizeObserver(tabArrows).observe(tabsEl);$('#tabL').onclick=()=>tabsEl.scrollBy({left:-180,behavior:'smooth'});$('#tabR').onclick=()=>tabsEl.scrollBy({left:180,behavior:'smooth'});
tabsEl.addEventListener('wheel',e=>{if(Math.abs(e.deltaY)>Math.abs(e.deltaX)){tabsEl.scrollLeft+=e.deltaY;e.preventDefault()}},{passive:false});
function openTab(k){$$('.tabs button').forEach(b=>{b.setAttribute('aria-selected',b.dataset.tab===k);if(b.dataset.tab===k)b.scrollIntoView({block:'nearest',inline:'nearest'})});$$('.tabbody section').forEach(s=>s.hidden=s.dataset.tab!==k);S.tab=k;try{localStorage.setItem('globus.tab',k)}catch(e){}}
$('#sheetBtn').onclick=()=>$('#panel').classList.toggle('open');
const mEl=$('#mElong'),mMan=$('#mManual');
mMan.onchange=()=>{S.manual=mMan.checked;if(S.manual)S.elong=Math.round(ST.elong||90);mEl.value=S.elong};
mEl.oninput=()=>{S.manual=true;mMan.checked=true;S.elong=+mEl.value};
$$('#phBtns button').forEach(b=>b.onclick=()=>{S.manual=true;mMan.checked=true;S.elong=+b.dataset.el;mEl.value=S.elong});
$('#mIncl').onchange=e=>{S.incl=e.target.checked};
$$('#seaBtns button').forEach(b=>b.onclick=()=>{S.ms=ghostDates()[+b.dataset.sea];S.playing=false;if(S.view!=='seasons'&&S.view!=='earth')goView('seasons',true);updTime()});
const seaLat=$('#seaLat');seaLat.oninput=()=>{S.seaLat=+seaLat.value};
$('#v0').oninput=e=>{S.v0=+e.target.value;$('#vOut').textContent=nf(S.v0,2)+' km/s'};
$$('#vPre button').forEach(b=>b.onclick=()=>{S.v0=+b.dataset.v;$('#v0').value=S.v0;$('#vOut').textContent=nf(S.v0,2)+' km/s';fire()});
$('#fire').onclick=fire;
$('#pmag').oninput=e=>{S.pmag=+e.target.value;$('#pmagV').textContent=S.pmag+'×';if(S.view!=='system')goView('system')};
$('#starB').oninput=e=>{S.starB=+e.target.value/100;$('#starV').textContent=e.target.value+'%'};
$('#lblSize').onchange=e=>{document.body.classList.remove('lbl-s','lbl-l');if(e.target.value!=='m')document.body.classList.add('lbl-'+e.target.value)};
$('#gravChk').onchange=e=>{S.fx.grav=e.target.checked?1:0;syncFx();if(S.fx.grav&&S.view!=='earth')goView('earth',true)};
$('#mass').oninput=e=>{S.mass=+e.target.value;renderWeights()};
const FXK=['sunArc','dso','radec','altaz','orbits','labels','atmo','clouds','stars','grid','axis','cones','rays','sats','cities','grav','realMoon','realScale','dwarf','moons','belt','hz','geo','skyPl','skylines'];
function renderFx(){$('#fxList').innerHTML=FXK.map(k=>`<label class="row"><input type="checkbox" data-fx="${k}" ${S.fx[k]?'checked':''}><span>${esc(t('fx_'+k))}</span></label>`).join('');
}
document.addEventListener('change',e=>{const i=e.target.closest&&e.target.closest('input[data-fx]');if(!i)return;const k=i.dataset.fx;S.fx[k]=i.checked?1:0;if(k==='stars'&&!i.checked)S.fx.radec=0;
 if(k==='realScale'||k==='geo'){layoutKey='';if(i.checked&&S.view!=='system')goView('system')}if((k==='hz'||k==='belt'||k==='dwarf'||k==='moons')&&i.checked&&S.view!=='system')goView('system');
 if((k==='skyPl'||k==='skylines')&&i.checked&&S.view!=='observer')goView('observer');if(k==='sunArc'&&i.checked&&S.view!=='observer'&&S.view!=='planet')goView('observer');if(i.checked){const v=S.view;
  if(['grav','cones','rays','sats','cities','realMoon'].includes(k)&&v!=='earth')goView('earth',true);
  else if(['atmo','clouds','grid','axis'].includes(k)&&v!=='earth'&&v!=='system')goView('earth',true);
  else if(['radec','altaz'].includes(k)&&v!=='observer')goView('observer');
  if(k==='radec')S.fx.stars=1;
  else if(k==='dso'&&v!=='observer'&&v!=='planet')goView('observer');
  if(['dso','stars','skyPl','radec','altaz'].includes(k)&&S.view==='observer'&&sunAlt(S.ms,S.lat,S.lon).alt>-6)toast(t('nightOnly'))}
 syncFx();renderChips()});
function syncFx(){$$('input[data-fx]').forEach(i=>i.checked=!!S.fx[i.dataset.fx]);$('#gravChk').checked=!!S.fx.grav;if(S.view==='earth'&&typeof renderChips==='function')renderChips()}
const PROOFS=['lunar','ships','sunset','stars','erat','zones','polar','curve','flight','gps','planets','gravity','phases','solar'];
function renderProofs(){$('#proofList').innerHTML=PROOFS.map(id=>`<div class="card"><h3>${esc(t('pr_'+id+'_t'))}</h3><p>${esc(proofText(id))}</p><button class="act" data-proof="${id}">${esc(t('show'))}</button></div>`).join('')}
function proofText(id){if(id==='flight'){const a=city('syd'),b=city('scl');return t('pr_flight_x').replace('{g}',nf(Math.round(gcDist(a.lat,a.lon,b.lat,b.lon)/100)*100)).replace('{f}',nf(Math.round(flatDist(a.lat,a.lon,b.lat,b.lon)/100)*100))}return t('pr_'+id+'_x')}
document.addEventListener('click',e=>{const b=e.target.closest('[data-proof]');if(b)runProof(b.dataset.proof);const f=e.target.closest('[data-focus]');if(f)focusA(f.dataset.focus);const ec=e.target.closest('[data-ecl]');if(ec)showEclipse(+ec.dataset.ecl)});
function renderEcl(){const li=(e,i)=>`<li><span>${esc(fUTC(e[1]))}<small>${esc(t(e[2]))}${e[3]?' · '+esc(pick(e[3])):''}</small></span><button data-ecl="${i}">${esc(t('show'))}</button></li>`;
 $('#eclS').innerHTML=ECL.map((e,i)=>e[0]==='s'?li(e,i):'').join('');$('#eclL').innerHTML=ECL.map((e,i)=>e[0]==='l'?li(e,i):'').join('')}
function renderLatPre(){$('#latPre').innerHTML=['waw','tro','cai','sin','syd','mcm'].map(id=>`<button data-lat="${city(id).lat}">${esc(pick(city(id).n).replace(/ \(.*/,''))}</button>`).join('');$$('#latPre button').forEach(b=>b.onclick=()=>{S.seaLat=+b.dataset.lat;seaLat.value=S.seaLat})}
function renderSats(){const G=[['leo','satLeo'],['wx','satWx'],['tv','satTv'],['gps','satGps'],['gal','satGal']];
 $('#satGrp').innerHTML=G.map(([g,k])=>`<label class="row"><input type="checkbox" data-satg="${g}" ${S.satOn[g]?'checked':''}><span style="color:#${SATC[g].toString(16).padStart(6,'0')}">●</span> <span>${esc(t(k))} (${SATS.filter(s=>s.g===g).length})</span></label>`).join('');
 const rows=[];for(const s of SATS){if(s.g==='gps'||s.g==='gal'){if(!rows.some(r=>r.g===s.g))rows.push({...s,n:(s.g==='gps'?'GPS (USA)':'Galileo (UE)')+' ×'+SATS.filter(x=>x.g===s.g).length})}else rows.push(s)}
 $('#satT').innerHTML=`<tr><td></td><td>${esc(t('satAlt'))} · ${esc(t('satPer'))} · ${esc(t('satV'))}</td></tr>`+rows.map(s=>`<tr><td>${esc(s.n)}</td><td>${nf(s.alt)} km · ${esc(fDur(s.P))} · ${nf(s.v,2)} km/s</td></tr>`).join('')}
document.addEventListener('change',e=>{const c=e.target.closest&&e.target.closest('[data-satg]');if(!c)return;S.satOn[c.dataset.satg]=c.checked?1:0;if(c.checked&&!S.fx.sats){S.fx.sats=1;syncFx()}if(S.view!=='earth')goView('earth',true)});
function renderWeights(){$('#massOut').textContent=S.mass+' kg';const G=[['moon',1.62],...PL.map(p=>[p.k,p.g]),['sun',274]];
 $('#wT').innerHTML=G.map(([k,g])=>`<tr><td>${esc(t(k))} <small>(${nf(g,2)} m/s²)</small></td><td>${nf(S.mass*g/9.81,1)} kg · ${nf(S.mass*g)} N</td></tr>`).join('')}
function buildLang(){$('#lang').innerHTML=LANGS.map(l=>`<option value="${l}" ${l===L?'selected':''}>${LNAMES[l]}</option>`).join('')}
$('#lang').onchange=e=>{L=e.target.value;try{localStorage.setItem('globus.lang',L)}catch(er){}applyI18n()};
function applyI18n(){document.documentElement.lang=L;document.title=t('appName');$$('[data-i18n]').forEach(el=>el.textContent=t(el.dataset.i18n));
 setPin(!!S.pinOn);buildLang();renderFx();renderProofs();renderTours();renderSpace();renderSightUI();fillAltSel();renderFovUI();npKey='';dsoKey='';ephKey='';altKey='';pcKey='';$$('[data-i18n-ph]').forEach(el=>el.placeholder=t(el.dataset.i18nPh));renderEcl();renderLatPre();renderSats();renderWeights();renderChips();relabel();updTime();$('#vOut').textContent=nf(S.v0,2)+' km/s';phCache='';riseCache='';if(CAP)showCap();uiTick(true)}


// ================= space tab: search, time jumps, distances =================
const BODYK=()=>['sun',...PL.map(p=>p.k),'moon','halley'];
function bodyHelio(k,ms){if(k==='sun')return[0,0,0];if(k==='halley')return halleyXYZ(ms);if(k==='moon'){const e=helio(PL[2],ms),m=moonEcl(ms),r=m.km/AU,l=m.lam*D2R,b=m.bet*D2R;return[e[0]+r*Math.cos(b)*Math.cos(l),e[1]+r*Math.cos(b)*Math.sin(l),e[2]+r*Math.sin(b)]}return helio(PL.find(p=>p.k===k),ms)}
function renderSpace(){const opts=sel=>BODYK().map(k=>`<option value="${k}" ${k===sel?'selected':''}>${esc(t(k))}</option>`).join('');$('#dA').innerHTML=opts(S.dA||'earth');$('#dB').innerHTML=opts(S.dB||'mars');
 $('#jumps').innerHTML=[['y',-1,'uY'],['m',-1,'uMo'],['d',-1,'uD'],['h',-1,'uH'],['n',-10,'uMin'],['n',-1,'uMin'],['n',1,'uMin'],['n',10,'uMin'],['h',1,'uH'],['d',1,'uD'],['m',1,'uMo'],['y',1,'uY']].map(j=>`<button data-jump="${j[0]}${j[1]}">${j[1]<0?'−':'+'}${Math.abs(j[1])} ${esc(t(j[2]))}</button>`).join('');
 $('#qList').innerHTML=searchItems().map(i=>`<option value="${esc(i.l)}"></option>`).join('');distKey=''}
$('#dA').onchange=e=>{S.dA=e.target.value;distKey=''};$('#dB').onchange=e=>{S.dB=e.target.value;distKey=''};
document.addEventListener('click',e=>{const b=e.target.closest('[data-jump]');if(!b)return;const u=b.dataset.jump[0],n=+b.dataset.jump.slice(1),d=new Date(S.ms);if(u==='y')d.setUTCFullYear(d.getUTCFullYear()+n);else if(u==='m')d.setUTCMonth(d.getUTCMonth()+n);else if(u==='d')d.setUTCDate(d.getUTCDate()+n);else if(u==='h')d.setTime(d.getTime()+n*36e5);else d.setTime(d.getTime()+n*6e4);S.ms=d.getTime();S.playing=false;npKey='';updTime()});
let distKey='';
function distUpd(ms){const key=(S.dA||'earth')+(S.dB||'mars')+Math.floor(ms/36e5)+L;if(key===distKey)return;distKey=key;const a=bodyHelio(S.dA||'earth',ms),b=bodyHelio(S.dB||'mars',ms),d=Math.hypot(a[0]-b[0],a[1]-b[1],a[2]-b[2]),km=d*AU,pd=km/17/86400;
 $('#distT').innerHTML=row(t('dDist'),`${nf(d,d<.01?5:3)} AU · ${km<1e7?nf(km)+' km':nf(km/1e6,1)+' mln km'}`)+row(t('dLight'),fDur(km/CKMS))+row(t('dPlane'),km/900<24*365?`${nf(km/900/24,1)} ${t('days')}`:`${nf(km/900/8766)} ${t('years')}`)+row(t('dProbe'),pd<730?`${nf(pd,1)} ${t('days')}`:`${nf(pd/365.25,1)} ${t('years')}`)}
function searchItems(){const it=[],add=(l,f)=>it.push({l,f});add(t('sun'),()=>goBody('sun'));for(const p of PL)add(t(p.k),()=>goBody(p.k));add(t('halley'),()=>goBody('halley'));for(const m of MOONS)add(pick(m.n),()=>goBody(m.k));
 add(t('moon'),goMoon);for(const c of CITIES)add(pick(c.n),()=>{goView('earth',true);setPlace(c.id,true)});for(const[st,n]of STL)add(pick(n),()=>goStar(st));
 for(const x of STARCAT){const nm=starName(x[0]);add(nm,()=>goStar(x[0]));if(nm!==x[0]&&/^[A-Z][a-z]+( [A-Z][a-z]+)?$/.test(x[0]))add(x[0],()=>goStar(x[0]))}
 for(const d of DSO){add(dsoName(d),()=>goDso(d));if(dsoName(d)!==d.id)add(d.id,()=>goDso(d))}return it}
function goBody(k){if((k==='pluto'||k==='halley')&&!S.fx.dwarf)S.fx.dwarf=1;if(k==='halley')S.fx.geo=0;if(MOONS.some(m=>m.k===k))S.fx.moons=1;syncFx();goView('system',true);later(()=>focusA(k))}
function goMoon(){goView('earth',true);updB(S.ms);const m=MB.grp.position.clone();camTo(camB,ctlB,m.clone().addScaledVector(perp(m),1.3).addScaledVector(m.clone().normalize(),-.7),m,2);S.bFocus='moon';renderChips()}
function goDso(d){if(S.view==='planet'){S.fx.dso=1;syncFx();S.ptrack={ra:d.ra,dec:d.dec};pLookRaDec(d.ra,d.dec);camP.fov=clamp(d.size/60*6,2,60);camP.updateProjectionMatrix();toast(dsoInfo(d));return}goTarget('dso:'+d.id);toast(dsoInfo(d))}
function goStar(n){const b=BRIGHT.find(x=>x[0]===n),sc=STARCAT.find(x=>x[0]===n);S.fx.stars=1;syncFx();if(S.view==='planet'){S.ptrack={ra:b[1],dec:b[2]};pLookRaDec(b[1],b[2]);camP.fov=30;camP.updateProjectionMatrix();if(sc)toast(starInfo(sc));return}goView('observer',true);if(sc)setTimeout(()=>toast(starInfo(sc)),50);S.track={ra:b[1],dec:b[2]};const aa=altAz(b[1]*15,b[2],S.lat,S.lon,S.ms);S.az=aa.az;S.alt=clamp(aa.alt,-5,80);camO.fov=50;camO.updateProjectionMatrix();
 const sa=sunAlt(S.ms,S.lat,S.lon).alt;$('#qOut').textContent=aa.alt<0?t('belowHorizon'):sa>-6?t('starDay'):''}
function doSearch(){const q=$('#q').value.trim().toLowerCase();if(!q)return;const it=searchItems(),f=it.find(i=>i.l.toLowerCase()===q)||it.find(i=>i.l.toLowerCase().startsWith(q))||it.find(i=>i.l.toLowerCase().includes(q));
 $('#qOut').textContent=f?'':t('notFound');if(f){$('#panel').classList.remove('open');f.f()}}
$('#qGo').onclick=doSearch;$('#q').addEventListener('keydown',e=>{if(e.key==='Enter'){e.preventDefault();doSearch()}});


// ================= time zone display =================
function fT(ms,o){o=o||{timeStyle:'short'};if(S.tz==='utc')return fdate(ms,{...o,timeZone:'UTC'})+' UTC';if(S.tz==='sol')return fdate(ms+S.lon/15*36e5,{...o,timeZone:'UTC'})+' ☉';return fdate(ms,o)}
const hms=(deg,h)=>{let v=h?n360(deg)/15:Math.abs(deg);const a=Math.floor(v),bm=(v-a)*60,b=Math.floor(bm),c=(bm-b)*60;return h?`${a}h ${String(b).padStart(2,'0')}m ${c.toFixed(0).padStart(2,'0')}s`:`${deg<0?'−':'+'}${a}° ${String(b).padStart(2,'0')}′ ${c.toFixed(0).padStart(2,'0')}″`};
let toastT=0;function toast(msg){const e=$('#toast');e.textContent=msg;e.hidden=!msg;clearTimeout(toastT);if(msg)toastT=setTimeout(()=>e.hidden=true,5000)}

// ================= deep-sky catalogue =================
const DSO=[
['M1',5.575,22.017,'snr',8.4,6,6500,'Mgławica Kraba|Crab Nebula|Krebsnebel|Nebulosa del Cangrejo|Nébuleuse du Crabe|Крабоподібна туманність'],
['M8',18.06,-24.383,'neb',6,90,4100,'Mgławica Laguna|Lagoon Nebula|Lagunennebel|Nebulosa de la Laguna|Nébuleuse de la Lagune|Туманність Лагуна'],
['M13',16.695,36.467,'gc',5.8,20,22200,'Wielka Gromada w Herkulesie|Great Hercules Cluster|Herkuleshaufen|Gran Cúmulo de Hércules|Amas d\'Hercule|Скупчення Геркулеса'],
['M16',18.313,-13.783,'neb',6,35,7000,'Mgławica Orzeł|Eagle Nebula|Adlernebel|Nebulosa del Águila|Nébuleuse de l\'Aigle|Туманність Орел'],
['M17',18.347,-16.167,'neb',6,46,5500,'Mgławica Omega|Omega Nebula|Omeganebel|Nebulosa Omega|Nébuleuse Oméga|Туманність Омега'],
['M20',18.04,-23.033,'neb',6.3,28,5200,'Mgławica Trójlistna Koniczyna|Trifid Nebula|Trifidnebel|Nebulosa Trífida|Nébuleuse Trifide|Туманність Тройчаста'],
['M22',18.607,-23.9,'gc',5.1,32,10600,'M22|M22|M22|M22|M22|M22'],
['M27',19.993,22.717,'pn',7.4,8,1360,'Mgławica Hantle|Dumbbell Nebula|Hantelnebel|Nebulosa Dumbbell|Nébuleuse de l\'Haltère|Туманність Гантель'],
['M31',.712,41.267,'gal',3.4,190,2.5e6,'Galaktyka Andromedy|Andromeda Galaxy|Andromedagalaxie|Galaxia de Andrómeda|Galaxie d\'Andromède|Галактика Андромеди'],
['M33',1.565,30.65,'gal',5.7,70,2.7e6,'Galaktyka Trójkąta|Triangulum Galaxy|Dreiecksgalaxie|Galaxia del Triángulo|Galaxie du Triangle|Галактика Трикутника'],
['M42',5.588,-5.383,'neb',4,85,1344,'Wielka Mgławica w Orionie|Orion Nebula|Orionnebel|Nebulosa de Orión|Nébuleuse d\'Orion|Туманність Оріона'],
['M44',8.668,19.983,'oc',3.7,95,577,'Żłóbek|Beehive Cluster|Krippe|El Pesebre|Amas de la Ruche|Ясла'],
['M45',3.783,24.117,'oc',1.6,110,444,'Plejady|Pleiades|Plejaden|Pléyades|Pléiades|Плеяди'],
['M51',13.498,47.2,'gal',8.4,11,2.3e7,'Galaktyka Wir|Whirlpool Galaxy|Whirlpool-Galaxie|Galaxia del Remolino|Galaxie du Tourbillon|Галактика Вир'],
['M57',18.893,33.033,'pn',8.8,1.4,2570,'Mgławica Pierścień|Ring Nebula|Ringnebel|Nebulosa del Anillo|Nébuleuse de la Lyre|Туманність Кільце'],
['M63',13.263,42.033,'gal',8.6,12,2.9e7,'Galaktyka Słonecznik|Sunflower Galaxy|Sonnenblumengalaxie|Galaxia del Girasol|Galaxie du Tournesol|Галактика Соняшник'],
['M64',12.945,21.683,'gal',8.5,10,1.7e7,'Galaktyka Czarne Oko|Black Eye Galaxy|Black-Eye-Galaxie|Galaxia del Ojo Negro|Galaxie de l\'Œil noir|Галактика Чорне Око'],
['M81',9.927,69.067,'gal',6.9,27,1.2e7,'Galaktyka Bodego|Bode\'s Galaxy|Bodes Galaxie|Galaxia de Bode|Galaxie de Bode|Галактика Боде'],
['M82',9.93,69.683,'gal',8.4,11,1.2e7,'Galaktyka Cygaro|Cigar Galaxy|Zigarrengalaxie|Galaxia del Cigarro|Galaxie du Cigare|Галактика Сигара'],
['M87',12.513,12.383,'gal',8.6,8,5.3e7,'Virgo A (M87)|Virgo A (M87)|Virgo A (M87)|Virgo A (M87)|Virgo A (M87)|Діва A (M87)'],
['M101',14.053,54.35,'gal',7.9,29,2.1e7,'Galaktyka Wiatraczek|Pinwheel Galaxy|Feuerradgalaxie|Galaxia del Molinete|Galaxie du Moulinet|Галактика Вертушка'],
['M104',12.667,-11.617,'gal',8,9,3.1e7,'Galaktyka Sombrero|Sombrero Galaxy|Sombrerogalaxie|Galaxia del Sombrero|Galaxie du Sombrero|Галактика Сомбреро'],
['M97',11.247,55.017,'pn',9.9,3.4,2030,'Mgławica Sowa|Owl Nebula|Eulennebel|Nebulosa del Búho|Nébuleuse du Hibou|Туманність Сова'],
['M3',13.703,28.383,'gc',6.2,18,33900,'M3|M3|M3|M3|M3|M3'],
['M5',15.31,2.083,'gc',5.6,23,24500,'M5|M5|M5|M5|M5|M5'],
['M11',18.852,-6.267,'oc',5.8,14,6200,'Dzika Kaczka|Wild Duck Cluster|Wildentenhaufen|Cúmulo del Pato Salvaje|Amas du Canard sauvage|Дика Качка'],
['M15',21.5,12.167,'gc',6.2,18,33600,'M15|M15|M15|M15|M15|M15'],
['M35',6.148,24.333,'oc',5.3,28,2800,'M35|M35|M35|M35|M35|M35'],
['M92',17.285,43.133,'gc',6.4,14,26700,'M92|M92|M92|M92|M92|M92'],
['M7',17.898,-34.8,'oc',3.3,80,980,'Gromada Ptolemeusza|Ptolemy Cluster|Ptolemäus-Haufen|Cúmulo de Ptolomeo|Amas de Ptolémée|Скупчення Птолемея'],
['M6',17.668,-32.217,'oc',4.2,25,1600,'Gromada Motyl|Butterfly Cluster|Schmetterlingshaufen|Cúmulo de la Mariposa|Amas du Papillon|Скупчення Метелик'],
['M76',1.707,51.567,'pn',10.1,2.7,2500,'Mała Hantla|Little Dumbbell|Kleiner Hantelnebel|Pequeña Dumbbell|Petit Haltère|Мала Гантель'],
['M78',5.778,.05,'neb',8.3,8,1350,'M78|M78|M78|M78|M78|M78'],
['M83',13.617,-29.867,'gal',7.5,13,1.5e7,'Południowy Wiatraczek|Southern Pinwheel|Südliche Feuerradgalaxie|Molinete Austral|Moulinet austral|Південна Вертушка'],
['NGC 869/884',2.333,57.133,'oc',4.3,60,7500,'Podwójna Gromada w Perseuszu|Double Cluster|Doppelhaufen|Doble Cúmulo|Double amas de Persée|Подвійне скупчення'],
['NGC 7000',20.983,44.333,'neb',4,120,0,'Mgławica Ameryka Północna|North America Nebula|Nordamerikanebel|Nebulosa Norteamérica|Nébuleuse North America|Туманність Північна Америка'],
['IC 434',5.683,-2.45,'neb',6.8,8,1375,'Mgławica Koński Łeb|Horsehead Nebula|Pferdekopfnebel|Nebulosa Cabeza de Caballo|Nébuleuse de la Tête de Cheval|Туманність Кінська Голова'],
['NGC 6960/6992',20.85,30.7,'snr',7,180,2400,'Mgławica Welon|Veil Nebula|Cirrusnebel|Nebulosa del Velo|Dentelles du Cygne|Туманність Вуаль'],
['NGC 253',.793,-25.283,'gal',7.1,27,1.1e7,'Galaktyka w Rzeźbiarzu|Sculptor Galaxy|Sculptor-Galaxie|Galaxia del Escultor|Galaxie du Sculpteur|Галактика Скульптора'],
['NGC 5139',13.447,-47.483,'gc',3.9,55,17000,'Omega Centauri|Omega Centauri|Omega Centauri|Omega Centauri|Oméga du Centaure|Омега Центавра'],
['NGC 3372',10.75,-59.867,'neb',1,120,8500,'Mgławica Carina|Carina Nebula|Carinanebel|Nebulosa de la Quilla|Nébuleuse de la Carène|Туманність Кіля'],
['NGC 104',.402,-72.083,'gc',4.1,50,13000,'47 Tucanae|47 Tucanae|47 Tucanae|47 Tucanae|47 Tucanae|47 Тукана'],
['LMC',5.393,-69.75,'gal',.9,650,160000,'Wielki Obłok Magellana|Large Magellanic Cloud|Große Magellansche Wolke|Gran Nube de Magallanes|Grand Nuage de Magellan|Велика Магелланова Хмара'],
['SMC',.878,-72.833,'gal',2.7,320,200000,'Mały Obłok Magellana|Small Magellanic Cloud|Kleine Magellansche Wolke|Pequeña Nube de Magallanes|Petit Nuage de Magellan|Мала Магелланова Хмара'],
['NGC 7293',22.493,-20.833,'pn',7.6,25,650,'Mgławica Ślimak|Helix Nebula|Helixnebel|Nebulosa de la Hélice|Nébuleuse de l\'Hélice|Туманність Равлик'],
['NGC 2237',6.533,5.05,'neb',4.8,80,5200,'Mgławica Rozeta|Rosette Nebula|Rosettennebel|Nebulosa Roseta|Nébuleuse de la Rosette|Туманність Розетка'],
['NGC 1499',4.05,36.417,'neb',6,145,1000,'Mgławica Kalifornia|California Nebula|Kalifornianebel|Nebulosa California|Nébuleuse California|Туманність Каліфорнія'],
['IC 1805',2.55,61.45,'neb',6.5,60,7500,'Mgławica Serce|Heart Nebula|Herznebel|Nebulosa del Corazón|Nébuleuse du Cœur|Туманність Серце'],
['NGC 6888',20.2,38.35,'neb',7.4,18,5000,'Mgławica Półksiężyc|Crescent Nebula|Sichelnebel|Nebulosa Creciente|Nébuleuse du Croissant|Туманність Півмісяць']
].map(a=>({id:a[0],ra:a[1],dec:a[2],ty:a[3],mag:a[4],size:a[5],ly:a[6],n:a[7]}));
[['M32',.7116,40.865,'gal',8.1,8,2.5e6,'M32|M32|M32|M32|M32|M32'],['M110',.6728,41.685,'gal',8.5,22,2.7e6,'M110|M110|M110|M110|M110|M110'],['NGC 6822',19.7486,-14.8,'gal',8.8,15,1.6e6,'Galaktyka Barnarda|Barnard\'s Galaxy|Barnards Galaxie|Galaxia de Barnard|Galaxie de Barnard|Галактика Барнарда'],
 ['IC 1613',1.0814,2.133,'gal',9.2,16,2.4e6,'IC 1613|IC 1613|IC 1613|IC 1613|IC 1613|IC 1613'],['NGC 5128',13.4245,-43.019,'gal',6.8,26,1.2e7,'Centaurus A|Centaurus A|Centaurus A|Centaurus A|Centaurus A|Центавр A'],['NGC 4565',12.6058,25.988,'gal',9.6,16,4e7,'Galaktyka Igła|Needle Galaxy|Nadelgalaxie|Galaxia de la Aguja|Galaxie de l\'Aiguille|Галактика Голка'],
 ['NGC 891',2.3769,42.349,'gal',9.9,13,3e7,'NGC 891|NGC 891|NGC 891|NGC 891|NGC 891|NGC 891'],['M77',2.7114,-.013,'gal',8.9,7,4.7e7,'Cetus A (M77)|Cetus A (M77)|Cetus A (M77)|Cetus A (M77)|Cetus A (M77)|Кит A (M77)'],['M106',12.3161,47.304,'gal',8.4,18,2.35e7,'M106|M106|M106|M106|M106|M106'],
 ['M94',12.8481,41.12,'gal',8.2,11,1.6e7,'M94|M94|M94|M94|M94|M94'],['M65',11.3153,13.092,'gal',9.3,9,3.5e7,'M65 (Tryplet Lwa)|M65 (Leo Triplet)|M65 (Leo-Triplett)|M65 (Triplete de Leo)|M65 (Triplet du Lion)|M65 (Триплет Лева)'],['M66',11.3375,12.991,'gal',8.9,9,3.6e7,'M66 (Tryplet Lwa)|M66 (Leo Triplet)|M66 (Leo-Triplett)|M66 (Triplete de Leo)|M66 (Triplet du Lion)|M66 (Триплет Лева)'],
 ['NGC 4631',12.7016,32.541,'gal',9.2,15,2.5e7,'Galaktyka Wieloryb|Whale Galaxy|Walgalaxie|Galaxia de la Ballena|Galaxie de la Baleine|Галактика Кит'],['NGC 1300',3.3283,-19.411,'gal',10.4,6,6.1e7,'NGC 1300|NGC 1300|NGC 1300|NGC 1300|NGC 1300|NGC 1300'],['NGC 1365',3.5636,-36.141,'gal',9.6,11,5.6e7,'NGC 1365|NGC 1365|NGC 1365|NGC 1365|NGC 1365|NGC 1365'],
 ['M49',12.4964,8,'gal',8.4,10,5.6e7,'M49|M49|M49|M49|M49|M49'],['M60',12.7278,11.553,'gal',8.8,7,5.5e7,'M60|M60|M60|M60|M60|M60'],['M84',12.4177,12.887,'gal',9.1,6,6e7,'M84|M84|M84|M84|M84|M84'],['M86',12.4364,12.946,'gal',8.9,9,5.2e7,'M86|M86|M86|M86|M86|M86'],
 ['M100',12.3819,15.822,'gal',9.3,7,5.5e7,'M100|M100|M100|M100|M100|M100'],['M61',12.3656,4.474,'gal',9.7,6,5.25e7,'M61|M61|M61|M61|M61|M61'],['M74',1.6111,15.783,'gal',9.4,10,3.2e7,'Galaktyka Fantom|Phantom Galaxy|Phantom-Galaxie|Galaxia Fantasma|Galaxie fantôme|Галактика Фантом'],
 ['NGC 2403',7.6153,65.602,'gal',8.4,22,8e6,'NGC 2403|NGC 2403|NGC 2403|NGC 2403|NGC 2403|NGC 2403'],['NGC 7331',22.6178,34.416,'gal',9.5,10,4e7,'NGC 7331|NGC 7331|NGC 7331|NGC 7331|NGC 7331|NGC 7331'],
 ['HCG 92',22.6,33.966,'gal',13,3,2.9e8,'Kwintet Stephana|Stephan\'s Quintet|Stephans Quintett|Quinteto de Stephan|Quintette de Stephan|Квінтет Стефана'],['ESO 350-40',.6283,-33.717,'gal',15,1.1,5e8,'Galaktyka Koło Wozu|Cartwheel Galaxy|Wagenradgalaxie|Galaxia Rueda de Carro|Galaxie de la Roue de Chariot|Галактика Колесо Воза'],
 ['NGC 4038/39',12.0322,-18.867,'gal',10.3,5,4.5e7,'Galaktyki Czułki|Antennae Galaxies|Antennen-Galaxien|Galaxias Antena|Galaxies des Antennes|Галактики Антени'],['PGC 54559',15.2869,21.585,'gal',16,.3,6e8,'Obiekt Hoaga|Hoag\'s Object|Hoags Objekt|Objeto de Hoag|Objet de Hoag|Об\'єкт Гоага'],
 ['IC 1101',15.1817,5.744,'gal',14.7,1.2,1.04e9,'IC 1101 (jedna z największych galaktyk)|IC 1101 (one of the largest galaxies)|IC 1101 (eine der größten Galaxien)|IC 1101 (una de las mayores galaxias)|IC 1101 (l\'une des plus grandes galaxies)|IC 1101 (одна з найбільших галактик)'],
 ['Abell 1656',12.9932,27.959,'gal',11.7,120,3.2e8,'Gromada w Warkoczu Bereniki|Coma Cluster|Coma-Haufen|Cúmulo de Coma|Amas de Coma|Скупчення Волосся Вероніки'],['Fornax dSph',2.6667,-34.45,'gal',9.3,17,4.6e5,'Karłowata galaktyka w Piecu|Fornax Dwarf|Fornax-Zwerggalaxie|Enana de Fornax|Naine du Fourneau|Карликова галактика Печі'],
 ['Sculptor dSph',1.0,-33.7,'gal',10,40,2.9e5,'Karłowata w Rzeźbiarzu|Sculptor Dwarf|Sculptor-Zwerggalaxie|Enana del Escultor|Naine du Sculpteur|Карликова галактика Скульптора'],['Draco dSph',17.3367,57.915,'gal',10.9,35,2.6e5,'Karłowata w Smoku|Draco Dwarf|Draco-Zwerggalaxie|Enana de Draco|Naine du Dragon|Карликова галактика Дракона'],
 ['Leo I',10.1408,12.307,'gal',11.2,10,8.2e5,'Leo I|Leo I|Leo I|Leo I|Leo I|Лев I'],['Sgr dSph',18.917,-30.5,'gal',4.5,450,7e4,'Karłowata w Strzelcu|Sagittarius Dwarf|Sagittarius-Zwerggalaxie|Enana de Sagitario|Naine du Sagittaire|Карликова галактика Стрільця'],
 ['Sgr A*',17.761,-29.008,'bh',25,.1,26700,'Centrum Drogi Mlecznej (Sgr A*)|Milky Way centre (Sgr A*)|Zentrum der Milchstraße (Sgr A*)|Centro de la Vía Láctea (Sgr A*)|Centre de la Voie lactée (Sgr A*)|Центр Чумацького Шляху (Sgr A*)']
].forEach(a=>DSO.push({id:a[0],ra:a[1],dec:a[2],ty:a[3],mag:a[4],size:a[5],ly:a[6],n:a[7]}));
const dsoName=d=>{const n=pick(d.n);return n===d.id?d.id:`${d.id} · ${n}`};

// ================= any object: RA/Dec, altitude =================
function objList(){return[['moon',t('moon')],...PL.filter(p=>p.k!=='earth'&&!p.dwarf).map(p=>[p.k,t(p.k)]),...DSO.map(d=>['dso:'+d.id,dsoName(d)]),...BRIGHT.map(b=>['star:'+b[0],starName(b[0])])]}
const objName=k=>{const f=objList().find(o=>o[0]===k);return f?f[1]:k};
function raDecOf(k,ms){const s=sunEcl(ms);
 if(k==='sun')return toEq(s.lam,0,s.eps);if(k==='moon'){const m=moonEcl(ms);return{...toEq(m.lam,m.bet,s.eps),km:m.km}}
 if(k.startsWith('dso:')){const d=DSO.find(x=>'dso:'+x.id===k);return{ra:d.ra*15,dec:d.dec}}
 if(k.startsWith('star:')){const b=BRIGHT.find(x=>'star:'+x[0]===k);return{ra:b[1]*15,dec:b[2]}}
 const p=PL.find(x=>x.k===k),q=helio(p,ms),e=helio(PL[2],ms),x=q[0]-e[0],y=q[1]-e[1],z=q[2]-e[2],r=Math.hypot(x,y,z);return{...toEq(Math.atan2(y,x)*R2D,Math.asin(z/r)*R2D,s.eps),au:r}}
function altOf(k,ms,lat,lon){const q=raDecOf(k,ms),a=altAz(q.ra,q.dec,lat,lon,ms);if(k==='moon')a.alt-=Math.asin(RE/q.km)*R2D*Math.cos(a.alt*D2R);return a}
const H0={sun:-.833,moon:.125};
function crossings(f,t0,t1,step){step=step||5*6e4;const out=[];let fa=f(t0);for(let tt=t0+step;tt<=t1;tt+=step){const fb=f(tt);if((fa<0)!==(fb<0))out.push({t:bisect(f,tt-step,tt),up:fb>=0});fa=fb}return out}
function nightStart(ms,lon){const sol=ms+lon/15*36e5,d=new Date(sol);let st=Date.UTC(d.getUTCFullYear(),d.getUTCMonth(),d.getUTCDate(),12)-lon/15*36e5;if(sol%864e5<12*36e5)st-=864e5;return st}

// ================= night plan, altitude chart, DSO list, ephemeris =================
let NP=null,npKey='';
function nightPlan(){const lat=S.lat,lon=S.lon,t0=nightStart(S.ms,lon),t1=t0+864e5,key=[lat,lon,t0].join();if(key===npKey&&NP)return NP;npKey=key;
 const sa=x=>sunAlt(x,lat,lon).alt,ev={};for(const[h,k]of[[-.833,'s'],[-6,'c'],[-12,'n'],[-18,'a']]){const cr=crossings(x=>sa(x)-h,t0,t1,6e5);ev[k+'D']=(cr.find(c=>!c.up)||{}).t;ev[k+'U']=(cr.filter(c=>c.up).pop()||{}).t}
 const mc=crossings(x=>altOf('moon',x,lat,lon).alt-H0.moon,t0,t1,6e5);ev.mR=(mc.find(c=>c.up)||{}).t;ev.mS=(mc.find(c=>!c.up)||{}).t;
 const mid=ev.aD&&ev.aU?(ev.aD+ev.aU)/2:t0+432e5,s=sunEcl(mid),m=moonEcl(mid);ev.ill=(1-Math.cos(m.bet*D2R)*Math.cos((m.lam-s.lam)*D2R))/2;
 let dark=0,d0=ev.aD,d1=ev.aU;ev.darkFrom=d0;if(d0&&d1&&d1>d0){for(let x=d0;x<d1;x+=5*6e4)if(altOf('moon',x,lat,lon).alt<0)dark+=5}ev.dark=dark;
 ev.win=d0&&d1&&d1>d0?[d0,d1]:ev.nD&&ev.nU&&ev.nU>ev.nD?[ev.nD,ev.nU]:ev.cD&&ev.cU&&ev.cU>ev.cD?[ev.cD,ev.cU]:[t0+6*36e5,t0+18*36e5];NP={t0,t1,ev};return NP}
function renderNight(){const P=nightPlan(),e=P.ev,f=x=>x?fT(x):'—';
 $('#nightT').innerHTML=row(t('nSunset'),f(e.sD))+row(t('nCivil'),f(e.cD))+row(t('nNaut'),f(e.nD))+row(t('nAstro'),e.aD?f(e.aD):t('noAstro'))+row(t('nDawnA'),e.aU?f(e.aU):'—')+row(t('nSunrise'),f(e.sU))+
  row(t('nMoonRise')+' / '+t('nMoonSet'),`${f(e.mR)} / ${f(e.mS)}`)+row(t('illum'),nf(e.ill*100)+'%')+row(t('nDark'),e.aD&&e.aU?fHM(e.dark/60)+' h':'—')}
const altCv=$('#altCv'),acx=altCv.getContext('2d');let altKey='';
function drawAlt(force){const w=altCv.clientWidth,h=altCv.clientHeight;if(!w)return;const P=nightPlan(),k=S.target||'dso:M31',key=[w,h,P.t0,S.lat,S.lon,k,L,S.tz,Math.floor(S.ms/3e5)].join();if(key===altKey&&!force)return;altKey=key;
 const pr=Math.min(devicePixelRatio||1,2);altCv.width=w*pr;altCv.height=h*pr;const x=acx;x.setTransform(pr,0,0,pr,0,0);const l=30,r=6,tp=6,b=20,Wd=w-l-r,Hd=h-tp-b,X=tm=>l+Wd*(tm-P.t0)/864e5,Yv=a=>tp+Hd*(1-clamp(a,0,90)/90);
 for(let i=0;i<144;i++){const tm=P.t0+i*6e5,a=sunAlt(tm,S.lat,S.lon).alt;x.fillStyle=a>0?'#2c4c72':a>-6?'#22395c':a>-12?'#182a48':a>-18?'#101d34':'#080f1e';x.fillRect(X(tm),tp,Wd/144+1,Hd)}
 x.strokeStyle='rgba(255,255,255,.12)';x.font='11px Inter,sans-serif';x.fillStyle='#9aa6bd';for(const a of[0,30,60,90]){x.beginPath();x.moveTo(l,Yv(a));x.lineTo(l+Wd,Yv(a));x.stroke();x.fillText(a+'°',2,Yv(a)+4)}
 for(let i=0;i<=12;i+=2){const tm=P.t0+i*2*36e5;x.fillText(fT(tm).replace(/ (UTC|☉)$/,''),X(tm)-14,h-5)}
 const curve=(kk,col,dash,wd)=>{x.beginPath();let pen=false,best={a:-90};for(let i=0;i<=288;i++){const tm=P.t0+i*3e5,a=altOf(kk,tm,S.lat,S.lon).alt;if(a>best.a)best={a,t:tm};if(a>=0){pen?x.lineTo(X(tm),Yv(a)):x.moveTo(X(tm),Yv(a));pen=true}else pen=false}x.setLineDash(dash);x.strokeStyle=col;x.lineWidth=wd;x.stroke();x.setLineDash([]);return best};
 curve('moon','rgba(220,228,245,.7)',[4,4],1.5);const best=curve(k,'#ffb547',[],2.4);
 if(S.ms>P.t0&&S.ms<P.t1){x.strokeStyle='#5ed39a';x.lineWidth=1.5;x.beginPath();x.moveTo(X(S.ms),tp);x.lineTo(X(S.ms),tp+Hd);x.stroke()}
 let up=0;const[w0,w1]=P.ev.win;for(let tm=w0;tm<w1;tm+=5*6e4)if(altOf(k,tm,S.lat,S.lon).alt>=30)up+=5;
 $('#altInfo').textContent=`${t('altBest')}: ${best.a>0?nf(best.a,1)+'° · '+fT(best.t):t('neverUp')} · ${t('altAbove')}: ${fHM(up/60)} h`}
new ResizeObserver(()=>drawAlt(true)).observe(altCv);
function fillAltSel(){$('#altObj').innerHTML=objList().map(o=>`<option value="${esc(o[0])}" ${o[0]===(S.target||'dso:M31')?'selected':''}>${esc(o[1])}</option>`).join('')}
$('#altObj').onchange=e=>{S.target=e.target.value;drawAlt(true)};
let dsoKey='';
function renderDSO(force){const P=nightPlan(),ty=$('#dsoTy').value,only=$('#dsoVis').checked,key=[P.t0,S.lat,S.lon,ty,only,L,S.tz].join();if(key===dsoKey&&!force)return;dsoKey=key;const[w0,w1]=P.ev.win;
 const rows=DSO.filter(d=>ty==='all'||d.ty===ty).map(d=>{let best={a:-90,t:w0};for(let tm=w0;tm<=w1;tm+=15*6e4){const a=altOf('dso:'+d.id,tm,S.lat,S.lon).alt;if(a>best.a)best={a,t:tm}}return{d,best}}).filter(r=>!only||r.best.a>=20).sort((a,b)=>b.best.a-a.best.a);
 const dist=ly=>!ly?'':ly>=1e6?` · ${nf(ly/1e6,1)} ${t('mlnLy')}`:` · ${nf(ly)} ${t('ly')}`;
 $('#dsoList').innerHTML=rows.length?rows.map(r=>`<li><span><b>${esc(dsoName(r.d))}</b><small>${esc(t('ty_'+r.d.ty))} · ${nf(r.d.mag,1)} mag · ${nf(r.d.size,r.d.size<10?1:0)}′${esc(dist(r.d.ly))}</small><small>${esc(t('dsoMax'))}: ${r.best.a>0?nf(r.best.a)+'° · '+esc(fT(r.best.t)):esc(t('neverUp'))}</small></span><span class="bb"><button data-goobj="dso:${esc(r.d.id)}">${esc(t('dsoSky'))}</button><button data-chart="dso:${esc(r.d.id)}">${esc(t('dsoChart'))}</button></span></li>`).join(''):`<li>${esc(t('noneW'))}</li>`}
$('#dsoTy').onchange=()=>renderDSO();$('#dsoVis').onchange=()=>renderDSO();
document.addEventListener('click',e=>{const g=e.target.closest('[data-goobj]');if(g){$('#panel').classList.remove('open');goTarget(g.dataset.goobj)}const c=e.target.closest('[data-chart]');if(c){S.target=c.dataset.chart;fillAltSel();drawAlt(true);$('#altCv').scrollIntoView({behavior:'smooth',block:'center'})}});
let ephKey='';
function renderEph(){const key=[Math.floor(S.ms/6e4),S.lat,S.lon,L,S.tz].join();if(key===ephKey)return;ephKey=key;const ms=S.ms,s=sunEcl(ms),sun=toEq(s.lam,0,s.eps);
 const rowsE=['sun','moon',...PL.filter(p=>p.k!=='earth'&&!p.dwarf).map(p=>p.k)].map(k=>{const q=raDecOf(k,ms),a=altOf(k,ms,S.lat,S.lon),h0=H0[k]!=null?H0[k]:-.5667,cr=crossings(x=>altOf(k,x,S.lat,S.lon).alt-h0,ms,ms+864e5,6e5);
  const tr=goldenMin(x=>-altOf(k,x,S.lat,S.lon).alt,ms,ms+864e5*.999);const el=Math.acos(clamp(Math.sin(q.dec*D2R)*Math.sin(sun.dec*D2R)+Math.cos(q.dec*D2R)*Math.cos(sun.dec*D2R)*Math.cos((q.ra-sun.ra)*D2R),-1,1))*R2D;
  const rs=(cr.find(c=>c.up)||{}).t,st=(cr.find(c=>!c.up)||{}).t;return`<tr><td>${esc(t(k))}</td><td>${hms(q.ra,1)}</td><td>${hms(q.dec)}</td><td>${nf(a.alt,1)}°</td><td>${rs?esc(fT(rs)):'—'}</td><td>${esc(fT(tr))}</td><td>${st?esc(fT(st)):'—'}</td><td>${k==='sun'?'—':nf(el,1)+'°'}</td></tr>`}).join('');
 $('#ephT').innerHTML=`<thead><tr><th></th><th>${esc(t('eRA'))}</th><th>${esc(t('eDec'))}</th><th>${esc(t('eAlt'))}</th><th>${esc(t('eRise'))}</th><th>${esc(t('eTransit'))}</th><th>${esc(t('eSet'))}</th><th>${esc(t('eElong'))}</th></tr></thead><tbody>${rowsE}</tbody>`}
function goTarget(k){S.target=k;if(k.startsWith('dso:'))S.fx.dso=1;S.fx.stars=1;syncFx();if(S.view==='planet'){const pb=PB.find(b=>b.k===k);if(pb){S.ptrack={k};pLook(pb.dir)}else{const q=raDecOf(k,S.ms);S.ptrack={ra:q.ra/15,dec:q.dec};pLookRaDec(q.ra/15,q.dec)}toast(objName(k));return}goView('observer',true);S.track={k};const a=altOf(k,S.ms,S.lat,S.lon);S.az=a.az;S.alt=clamp(a.alt,-5,85);
 const fv=fovDeg();camO.fov=S.fovSet.show?clamp(Math.max(fv.w,fv.h)*2.6,.3,100):(k.startsWith('dso:')?clamp(DSO.find(d=>'dso:'+d.id===k).size/60*5,2,60):40);camO.updateProjectionMatrix();
 const sa=sunAlt(S.ms,S.lat,S.lon).alt;toast(a.alt<0?`${objName(k)}: ${t('belowHorizon')}`:sa>-6&&k!=='moon'?`${objName(k)}: ${t('starDay')}`:objName(k));fillAltSel();drawAlt(true)}

// ================= field-of-view simulator =================
const SENSORS=[['apsc','APS-C 23.5×15.6',23.5,15.6,3.9],['ff','Full frame 36×24',36,24,5.9],['m43','Micro 4/3 17.3×13',17.3,13,3.75],['1in','1″ 13.2×8.8',13.2,8.8,2.4],['asi533','ZWO ASI533 11.3×11.3',11.31,11.31,3.76],['asi2600','ZWO ASI2600 23.5×15.7',23.5,15.7,3.76],['custom','']];
S.fovSet={mode:'cam',f:600,ap:80,sensor:'apsc',sw:23.5,sh:15.6,px:3.9,ef:25,afov:52,bar:1,show:false};
function fovDeg(){const F=S.fovSet;const Fe=F.f*F.bar;if(F.mode==='cam')return{w:2*Math.atan(F.sw/(2*Fe))*R2D,h:2*Math.atan(F.sh/(2*Fe))*R2D,cam:1};const tf=F.afov/(Fe/F.ef);return{w:tf,h:tf,cam:0}}
function renderFovUI(){const F=S.fovSet;$('#fvSensor').innerHTML=SENSORS.map(s=>`<option value="${s[0]}" ${s[0]===F.sensor?'selected':''}>${esc(s[0]==='custom'?t('custom'):s[1])}</option>`).join('');
 $$('[data-fv]').forEach(i=>{if(document.activeElement!==i)i.value=F[i.dataset.fv]});$('#fvMode').value=F.mode;$$('.fvCam').forEach(e=>e.hidden=F.mode!=='cam');$$('.fvEye').forEach(e=>e.hidden=F.mode==='cam');$('#fvShow').checked=F.show;calcFov()}
function calcFov(){const F=S.fovSet,fv=fovDeg(),Fe=F.f*F.bar,am=a=>a<1?nf(a*60,1)+'′':nf(a,2)+'°';let r=row(t('fovRes'),fv.cam?`${am(fv.w)} × ${am(fv.h)}`:am(fv.w))+row(t('fRatio'),'f/'+nf(Fe/F.ap,1));
 if(fv.cam)r+=row(t('scale'),nf(206.265*F.px/Fe,2)+' ″/px');else{const mg=Fe/F.ef;r+=row(t('mag'),nf(mg)+'×')+row(t('exitP'),nf(F.ap/mg,1)+' mm')+row(t('maxMag'),nf(2*F.ap)+'×')}
 r+=row(t('dawes'),nf(116/F.ap,2)+'″');const k=S.target;if(k&&k.startsWith('dso:')){const d=DSO.find(x=>'dso:'+x.id===k),fill=d.size/60/Math.max(fv.w,fv.h)*100;r+=row(objName(k),`${nf(d.size,d.size<10?1:0)}′ = ${nf(fill)}% ${t('ofFrame')}`)}$('#fovT').innerHTML=r}
$('#fvMode').onchange=e=>{S.fovSet.mode=e.target.value;renderFovUI()};$('#fvSensor').onchange=e=>{const s=SENSORS.find(x=>x[0]===e.target.value);S.fovSet.sensor=s[0];if(s[2]){S.fovSet.sw=s[2];S.fovSet.sh=s[3];S.fovSet.px=s[4]}renderFovUI()};
document.addEventListener('input',e=>{const i=e.target.closest('[data-fv]');if(!i)return;const v=parseFloat(String(i.value).replace(',','.'));if(isFinite(v)&&v>0){S.fovSet[i.dataset.fv]=v;if(['sw','sh','px'].includes(i.dataset.fv)){S.fovSet.sensor='custom';$('#fvSensor').value='custom'}calcFov()}});
$('#fvShow').onchange=e=>{S.fovSet.show=e.target.checked;if(S.fovSet.show){const fv=fovDeg();if(S.view!=='observer')goView('observer',true);camO.fov=clamp(Math.max(fv.w,fv.h)*2.6,.3,100);camO.updateProjectionMatrix()}};
$('#fvAim').onclick=()=>{S.fovSet.show=true;$('#fvShow').checked=true;goTarget(S.target||'dso:M31')};


// ================= sky from other worlds =================
const SP=new THREE.Scene(),camP=new THREE.PerspectiveCamera(60,1,1e-5,5e4);
const starsP=makeStars(2e4);SP.add(starsP.grp);starsP.grp.rotation.x=-23.4393*D2R;
const POLES={mercury:[281.01,61.45],venus:[272.76,67.16],mars:[317.681,52.887],jupiter:[268.057,64.495],saturn:[40.589,83.537],uranus:[257.311,-15.175],neptune:[299.36,43.46],pluto:[132.993,-6.163],moon:[266.86,65.64]};
const PSKY={mercury:null,moon:null,pluto:null,venus:{z:[.62,.5,.28],h:[.86,.7,.42],tw:[.6,.35,.15],g:[1,.9,.6],atm:1,veil:.85},mars:{z:[.42,.3,.2],h:[.8,.6,.42],tw:[.3,.5,.85],g:[.55,.7,1],atm:.85,veil:0},
 jupiter:{z:[.14,.2,.42],h:[.55,.6,.72],tw:[.6,.4,.3],g:[1,.9,.7],atm:.9,veil:0},saturn:{z:[.3,.28,.2],h:[.75,.68,.5],tw:[.6,.45,.3],g:[1,.9,.7],atm:.9,veil:0},uranus:{z:[.2,.45,.5],h:[.55,.8,.82],tw:[.3,.5,.55],g:[.8,1,1],atm:.8,veil:0},neptune:{z:[.08,.18,.5],h:[.3,.45,.85],tw:[.2,.3,.6],g:[.8,.9,1],atm:.8,veil:0}};
const PLIST=['moon','mercury','venus','mars','jupiter','saturn','uranus','neptune','pluto'];
S.pk='mars';S.plat=0;S.ptime=15;S.plon=0;S.paz=180;S.palt=20;
const pSkyMat=new THREE.ShaderMaterial({uniforms:{up:{value:V()},sun:{value:V()},zc:{value:new THREE.Color()},hc:{value:new THREE.Color()},tc:{value:new THREE.Color()},gc:{value:new THREE.Color()},atm:{value:0}},side:THREE.BackSide,depthWrite:false,
 vertexShader:`varying vec3 vD;void main(){vD=position;gl_Position=projectionMatrix*modelViewMatrix*vec4(position,1.);}`,
 fragmentShader:`uniform vec3 up;uniform vec3 sun;uniform vec3 zc;uniform vec3 hc;uniform vec3 tc;uniform vec3 gc;uniform float atm;varying vec3 vD;void main(){vec3 d=normalize(vD);float h=dot(d,up),sh=dot(sun,up),day=smoothstep(-.15,.12,sh)*atm,tw=exp(-pow((sh+.02)/.1,2.))*atm,mu=max(dot(d,sun),0.),hh=clamp(h,0.,1.);
 vec3 c=mix(hc*day+vec3(.01,.012,.02)*(1.-day),zc*day+vec3(.002,.003,.008)*(1.-day),pow(hh,.45));c+=tc*tw*pow(1.-hh,3.)*(.3+.7*pow(mu,4.))+gc*pow(mu,14.)*.5*(day+tw)*(1.+tw);if(h<0.)c*=.4;gl_FragColor=vec4(c,1.);}`});
const pSky=new THREE.Mesh(new THREE.SphereGeometry(1.2e4,64,32),pSkyMat);pSky.renderOrder=-10;pSky.frustumCulled=false;SP.add(pSky);
const groundMat=new THREE.ShaderMaterial({uniforms:{map:{value:moonTex},sunDir:{value:V()},haze:{value:new THREE.Color()},hz:{value:0}},vertexShader:VS,
 fragmentShader:`uniform sampler2D map;uniform vec3 sunDir;uniform vec3 haze;uniform float hz;varying vec2 vUv;varying vec3 vN;varying vec3 vP;void main(){vec3 n=normalize(vN);vec3 t=texture2D(map,vUv*6.).rgb*.6+texture2D(map,vUv).rgb*.4;float l=max(dot(n,sunDir),0.);vec3 c=t*(l*1.1+.02);float dd=length(vP-cameraPosition);c=mix(c,haze,clamp(1.-exp(-dd*45.),0.,.9)*hz);gl_FragColor=vec4(c,1.);}`});
const ground=new THREE.Mesh(new THREE.SphereGeometry(1,160,80),groundMat);SP.add(ground);
const pSunSpr=new THREE.Sprite(new THREE.SpriteMaterial({map:sunSpriteTex,depthWrite:false,transparent:true}));const pSunGlow=new THREE.Sprite(new THREE.SpriteMaterial({map:glowT,blending:THREE.AdditiveBlending,depthWrite:false,transparent:true}));SP.add(pSunSpr,pSunGlow);
const litMat=map=>new THREE.ShaderMaterial({uniforms:{map:{value:map},sunDir:{value:V()}},vertexShader:VS,fragmentShader:`uniform sampler2D map;uniform vec3 sunDir;varying vec2 vUv;varying vec3 vN;varying vec3 vP;void main(){float l=max(dot(normalize(vN),sunDir),0.);gl_FragColor=vec4(texture2D(map,vUv).rgb*(l*1.15+.01),1.);}`});
const PB=['sun',...PL.map(p=>p.k),'moon'].filter(k=>k!=='sun').map(k=>{const map=k==='earth'?eTex:k==='moon'?moonTex:PA[k].mesh.material.map||(PA[k].mesh.material.uniforms&&PA[k].mesh.material.uniforms.map.value);const m=new THREE.Mesh(new THREE.SphereGeometry(1,48,24),litMat(map));SP.add(m);return{k,m,dir:V(),dist:0}});
const PBpts=(()=>{const g=new THREE.BufferGeometry();g.setAttribute('position',new THREE.BufferAttribute(new Float32Array(PB.length*3),3));g.setAttribute('color',new THREE.BufferAttribute(new Float32Array(PB.length*3).fill(1),3));g.setAttribute('size',new THREE.BufferAttribute(new Float32Array(PB.length).fill(3),1));const mat=pointMat(),p=new THREE.Points(g,mat);p.frustumCulled=false;SP.add(p);return{g,mat,p}})();
const PCOLS={mercury:[.85,.8,.7],venus:[1,.97,.88],earth:[.6,.8,1],mars:[1,.55,.4],jupiter:[1,.93,.82],saturn:[1,.9,.7],uranus:[.7,.95,1],neptune:[.6,.7,1],pluto:[.9,.8,.7],moon:[.9,.9,.88]};
const PFR={up:V(),east:V(),north:V(),sun:V(),O:[0,0,0]};let pSunAlt=0;
function bodyAU(k,ms){if(k==='sun')return[0,0,0];if(k==='moon'){const e=helio(PL[2],ms),m=moonEcl(ms),r=m.km/AU,l=m.lam*D2R,b=m.bet*D2R;return[e[0]+r*Math.cos(b)*Math.cos(l),e[1]+r*Math.cos(b)*Math.sin(l),e[2]+r*Math.sin(b)]}return helio(PL.find(p=>p.k===k),ms)}
const a2v=(a,v)=>v.set(a[0],a[2],-a[1]);
function poleVec(k,v){const p=POLES[k]||[0,90],a=p[0]*D2R,d=p[1]*D2R,e=23.4393*D2R,x=Math.cos(d)*Math.cos(a),y=Math.cos(d)*Math.sin(a)*Math.cos(e)+Math.sin(d)*Math.sin(e),z=-Math.cos(d)*Math.sin(a)*Math.sin(e)+Math.sin(d)*Math.cos(e);return v.set(x,z,-y).normalize()}
const pRot=k=>k==='moon'?655.7:PL.find(p=>p.k===k).rot;
function solDay(k){if(k==='moon')return 29.53*24;const p=PL.find(q=>q.k===k),orb=365.25*24*Math.pow(p.el[0],1.5);return Math.abs(1/(1/p.rot-1/orb))}
function updPlanet(ms,dt){const k=S.pk,O=bodyAU(k,ms);PFR.O=O;const P=poleVec(k,V()),sgn=k==='moon'?1:Math.sign(pRot(k));
 a2v(O,tmp).negate().normalize();PFR.sun.copy(tmp);let ref=PFR.sun.clone();if(k==='moon'){const E=bodyAU('earth',ms);ref=a2v([E[0]-O[0],E[1]-O[1],E[2]-O[2]],V()).normalize()}
 const Se=ref.clone().addScaledVector(P,-ref.dot(P)).normalize(),Ex=V().crossVectors(P,Se),H=(k==='moon'?S.plon:(S.ptime-12)*15)*D2R*(k==='moon'?1:sgn),la=S.plat*D2R;
 PFR.up.copy(Se).multiplyScalar(Math.cos(H)).addScaledVector(Ex,Math.sin(H)).multiplyScalar(Math.cos(la)).addScaledVector(P,Math.sin(la)).normalize();
 PFR.east.crossVectors(P,PFR.up).multiplyScalar(sgn);if(PFR.east.lengthSq()<1e-8)PFR.east.set(1,0,0);PFR.east.normalize();PFR.north.crossVectors(PFR.up,PFR.east).normalize();
 if(S.playing&&k!=='moon'&&dt)S.ptime=((S.ptime+dt*speed()/3600/solDay(k)*24)%24+24)%24;
 const a=S.paz*D2R,e=S.palt*D2R,d=V().copy(PFR.north).multiplyScalar(Math.cos(e)*Math.cos(a)).addScaledVector(PFR.east,Math.cos(e)*Math.sin(a)).addScaledVector(PFR.up,Math.sin(e));camP.position.set(0,0,0);camP.up.copy(PFR.up);camP.lookAt(d);
 const h0=.0004;ground.position.copy(PFR.up).multiplyScalar(-(1+h0));const gm=k==='moon'?moonTex:(PA[k].mesh.material.map||moonTex);groundMat.uniforms.map.value=gm;groundMat.uniforms.sunDir.value.copy(PFR.sun);
 pSunAlt=Math.asin(clamp(PFR.sun.dot(PFR.up),-1,1))*R2D;const sk=PSKY[k],sa=Math.sin(pSunAlt*D2R);pSky.visible=true;const u=pSkyMat.uniforms;u.up.value.copy(PFR.up);u.sun.value.copy(PFR.sun);
 if(sk){u.zc.value.setRGB(...sk.z);u.hc.value.setRGB(...sk.h);u.tc.value.setRGB(...sk.tw);u.gc.value.setRGB(...sk.g);u.atm.value=sk.atm}else{u.atm.value=0;u.gc.value.setRGB(0,0,0)}
 const day=sk?smooth(-.15,.12,sa)*sk.atm:0;groundMat.uniforms.hz.value=sk?1:0;groundMat.uniforms.haze.value.setRGB(...(sk?sk.h:[0,0,0])).multiplyScalar(Math.max(.05,day));
 const sOp=clamp(1-day*1.15-(sk?sk.veil:0),0,1);starsP.mat.uniforms.op.value=sOp*(S.starB||1);starsP.mw.mat.uniforms.op.value=sOp*(sk?.6:1);starsP.grp.visible=!!S.fx.stars;
 const dS=Math.hypot(...O),angS=Math.atan(695700/(dS*AU));pSunSpr.position.copy(PFR.sun).multiplyScalar(3000);pSunSpr.scale.setScalar(Math.max(3000*2*angS/.72,4));pSunGlow.position.copy(pSunSpr.position);pSunGlow.scale.setScalar(clamp(520/dS,25,900));
 const pa=PBpts.g.attributes.position.array,ca=PBpts.g.attributes.color.array,za=PBpts.g.attributes.size.array;
 PB.forEach((b,i)=>{const B=bodyAU(b.k,ms),rel=[B[0]-O[0],B[1]-O[1],B[2]-O[2]],dO=Math.hypot(...rel),show=b.k!==k;b.dist=dO;a2v(rel,b.dir).normalize();const Rkm=b.k==='moon'?1737.4:PL.find(p=>p.k===b.k).rkm,ang=Math.atan(Rkm/(dO*AU)),D=500;
  b.m.visible=show&&ang>2e-4;b.m.position.copy(b.dir).multiplyScalar(D);b.m.scale.setScalar(D*Math.tan(ang));b.m.material.uniforms.sunDir.value.copy(a2v(B,tmp2).negate().normalize());
  const dSb=Math.max(.01,Math.hypot(...B)),flux=(Rkm/6371)**2/(dSb*dSb*dO*dO),pc=PCOLS[b.k]||[1,1,1],v=b.dir.clone().multiplyScalar(1.6e4);pa[i*3]=v.x;pa[i*3+1]=v.y;pa[i*3+2]=v.z;
  const vis=show?clamp(.35+.25*Math.log10(flux+1e-9)+.6,0,1):0;ca[i*3]=pc[0]*vis;ca[i*3+1]=pc[1]*vis;ca[i*3+2]=pc[2]*vis;za[i]=show?clamp(3.6+1.3*Math.log10(flux+1e-12),1.4,8):0});
 PBpts.g.attributes.position.needsUpdate=PBpts.g.attributes.color.needsUpdate=PBpts.g.attributes.size.needsUpdate=true;PBpts.mat.uniforms.op.value=clamp(1-day*.8-(sk?sk.veil*.7:0),.15,1);
 starsP.grp.position.copy(camP.position);pSky.position.copy(camP.position)}
for(const b of PB)b.lb=addLabel('P','pl',()=>`${t(b.k)} · ${b.dist<.02?nf(b.dist*AU)+' km':nf(b.dist,2)+' AU'}`,v=>v.copy(b.dir).multiplyScalar(1.6e4),{vis:()=>S.view==='planet'&&b.k!==S.pk,click:()=>pLook(b.dir)});
addLabel('P','pl',()=>t('sun'),v=>v.copy(pSunSpr.position),{vis:()=>S.view==='planet'});
for(const[az,k]of DIRS)addLabel('P','dir',()=>t(k),v=>v.copy(PFR.north).multiplyScalar(Math.cos(az*D2R)).addScaledVector(PFR.east,Math.sin(az*D2R)).addScaledVector(PFR.up,-.002).multiplyScalar(.05),{vis:()=>S.view==='planet'});
function pLook(dir){S.palt=clamp(Math.asin(clamp(dir.dot(PFR.up),-1,1))*R2D,-10,85);S.paz=n360(Math.atan2(dir.dot(PFR.east),dir.dot(PFR.north))*R2D)}
function pLookRaDec(raH,dec){const v=starV(raH,dec,1,V());starsP.grp.updateMatrixWorld(true);v.applyQuaternion(starsP.grp.quaternion);pLook(v.normalize())}
function renderPHud(){for(const b of PB)if(b.lb.shown)b.lb.el.textContent=b.lb.txt();const k=S.pk,O=PFR.O,dS=Math.hypot(...O);if(!dS)return;const E=bodyAU('earth',S.ms),toE=[E[0]-O[0],E[1]-O[1],E[2]-O[2]],dE=Math.hypot(...toE),sunV=[-O[0],-O[1],-O[2]],el=Math.acos(clamp(vdot(toE,sunV)/(dE*dS),-1,1))*R2D,angS=2*Math.atan(695700/(dS*AU))*R2D*60;
 const note=PSKY[k]===null?t('noAtm'):k==='venus'?t('venusNote'):k==='mars'?t('marsNote'):k==='moon'?t('moonNote'):t('gasNote');
 $('#hud').innerHTML=`<b>${esc(t(k))}</b> <span style="color:var(--mut)">${esc(k==='moon'?`${nf(S.plat,1)}°, ${nf(S.plon,1)}°`:`${nf(S.plat,1)}° · ${fHM(S.ptime)}`)}</span>`+
  `<div class="r"><span>${esc(t('obsSun'))}</span><span>${esc(t('alt'))} ${nf(pSunAlt,1)}° · ${nf(angS,angS<10?2:1)}′</span></div>`+
  `<div class="r"><span>${esc(t('pSunBright'))}</span><span>${nf(100/(dS*dS),dS>3?2:0)}%</span></div>`+
  `<div class="r"><span>${esc(t('pSolDay'))}</span><span>${solDay(k)>72?nf(solDay(k)/24,1)+' '+esc(t('days')):Math.floor(solDay(k))+' h '+Math.round(solDay(k)%1*60)+' min'}</span></div>`+
  `<div class="r"><span>${esc(t('earth'))}</span><span>${nf(dE*AU/1e6,1)} mln km · ${nf(el,1)}° ${esc(t('fromSun'))}</span></div>`+
  `<div class="r"><span>${esc(t('dLight'))} → ${esc(t('earth'))}</span><span>${esc(fDur(dE*AU/CKMS))}</span></div><div style="margin-top:4px;color:var(--mut);max-width:290px">${esc(note)}</div>`}
function planetChips(){const isM=S.pk==='moon';return`<label class="chip"><span class="sr">${esc(t('plFrom'))}</span><select id="pkSel">${PLIST.map(k=>`<option value="${k}" ${k===S.pk?'selected':''}>${esc(t('plFrom'))}: ${esc(t(k))}</option>`).join('')}</select></label>
 <label class="chip slid">${esc(t('plLat'))} <input type="range" id="pLat" min="-89" max="89" step="1" value="${S.plat}"></label>
 <label class="chip slid">${esc(isM?t('plLon'):t('plTime'))} <input type="range" id="pT" min="${isM?-180:0}" max="${isM?180:24}" step="${isM?1:.05}" value="${isM?S.plon:S.ptime}"></label>`}
function bindPlanetChips(){const s=$('#pkSel');if(!s)return;s.onchange=()=>{S.pk=s.value;renderChips();toast(t('farNote'))};$('#pLat').oninput=e=>S.plat=+e.target.value;$('#pT').oninput=e=>{if(S.pk==='moon')S.plon=+e.target.value;else{S.ptime=+e.target.value;S.playing=false;updTime()}}}

// ================= sky overlays: DSO markers, grids, FOV frame =================
const radecG=new THREE.Group();(()=>{const R0=1.9e4,add=(pts,o)=>{const l=new THREE.Line(new THREE.BufferGeometry().setFromPoints(pts),lineMat(0x6f9bff,o));l.frustumCulled=false;radecG.add(l)},v=(ra,dec)=>starV(ra,dec,R0,V());
 for(let h=0;h<24;h++){const p=[];for(let d=-80;d<=80;d+=4)p.push(v(h,d));add(p,h%6?.16:.3)}for(const d of[-75,-60,-45,-30,-15,15,30,45,60,75]){const p=[];for(let h=0;h<=24;h+=.25)p.push(v(h,d));add(p,.16)}})();starsB.grp.add(radecG);
const altazG=new THREE.Group();(()=>{const R0=1.75e4,p3=(az,al)=>V().set(Math.sin(az*D2R)*Math.cos(al*D2R)*R0,Math.sin(al*D2R)*R0,-Math.cos(az*D2R)*Math.cos(al*D2R)*R0),add=(pts,c,o)=>{const l=new THREE.Line(new THREE.BufferGeometry().setFromPoints(pts),lineMat(c,o));l.frustumCulled=false;altazG.add(l)};
 for(const al of[0,15,30,45,60,75]){const p=[];for(let az=0;az<=360;az+=3)p.push(p3(az,al));add(p,al?0x8fe3b0:0xffe08a,al?.2:.6)}for(let az=0;az<360;az+=30){const p=[];for(let al=0;al<=90;al+=3)p.push(p3(az,al));add(p,0x8fe3b0,.18)}})();SB.add(altazG);
const _m4=new THREE.Matrix4(),_nn=V();
for(const d of DSO.slice(0,DSO.findIndex(x=>x.id==='M32')))addDsoLabel(d,'B',starsB,()=>S.view==='observer'&&S.fx.dso&&starsB.mat.uniforms.op.value>.2);
function addDsoLabel(d,sk,grp,visf){const o=addLabel(sk,'dso',()=>dsoName(d),v=>{starV(d.ra,d.dec,grp.rad*.98,v);grp.grp.localToWorld(v)},{occ:sk==='B'?1:0,vis:visf,click:()=>{S.target='dso:'+d.id;fillAltSel();drawAlt(true);calcFov();toast(dsoInfo(d))}});o.el.textContent='';o.ring=document.createElement('i');o.span=document.createElement('span');o.el.append(o.ring,o.span);o.size=d.size}
const dsoInfo=d=>{const yr=new Date(S.ms).getUTCFullYear();return`${dsoName(d)} · ${t('ty_'+d.ty)} · ${nf(d.mag,1)} mag${d.ly?' · '+(d.ly>=1e6?nf(d.ly/1e6,1)+' '+t('mlnLy'):nf(d.ly)+' '+t('ly')):''}${d.ly?' · '+lightTxt(d.ly,yr):''}`};
const yrTxt=y=>y>0?String(Math.round(y)):(y>-2e4?nf(Math.round(1-y))+' '+t('yrBC'):nf(Math.round(-y/1e6*10)/10)+' '+t('mlnYrAgo'));
const starInfo=s=>{const yr=new Date(S.ms).getUTCFullYear();return`${starName(s[0])} · ${CONN[s[6]]||s[6]} · ${nf(s[3],2)} mag · ${t('sp_'+s[4])} · ${nf(s[5],s[5]<20?1:0)} ${t('ly')} · ${lightTxt(s[5],yr)}`};
const lightTxt=(ly,yr)=>ly>2e4?`${t('lightAgo')} ${ly>=1e6?nf(ly/1e6,1)+' '+t('mlnYrAgo'):nf(Math.round(ly/1000)*1000)+' '+t('yrAgo')}`:`${t('stLight')} ${yrTxt(yr-ly)}`;
for(const d of DSO.slice(DSO.findIndex(x=>x.id==='M32')))addDsoLabel(d,'B',starsB,()=>S.view==='observer'&&S.fx.dso&&starsB.mat.uniforms.op.value>.2);
for(const d of DSO)addDsoLabel(d,'P',starsP,()=>S.view==='planet'&&S.fx.dso&&starsP.mat.uniforms.op.value>.15);
const camFov=()=>S.view==='planet'?camP.fov:camO.fov;
for(const s of STARCAT)for(const[sk,grp,vw]of[['B',starsB,'observer'],['P',starsP,'planet']])addLabel(sk,'star sn',()=>starName(s[0]),v=>{starV(s[1],s[2],grp.rad*.995,v);grp.grp.localToWorld(v)},{occ:sk==='B'?1:0,vis:()=>S.view===vw&&S.fx.stars&&S.fx.labels&&grp.mat.uniforms.op.value>.25&&(s[3]<1.6||(s[3]<3.2&&camFov()<38)||camFov()<14),click:()=>{S.target='star:'+s[0];fillAltSel();toast(starInfo(s))}});
function skyPre(obs){radecG.visible=obs&&!!S.fx.radec;altazG.visible=obs&&!!S.fx.altaz;if(altazG.visible){_m4.makeBasis(OBS.east,OBS.up,_nn.copy(OBS.north).negate());altazG.quaternion.setFromRotationMatrix(_m4);altazG.position.copy(camO.position)}}
function skyPost(obs){const fb=$('#fovBox');if(S.view==='planet'&&S.fish==='off'){const pxu=(H/2)/Math.tan(camP.fov*D2R/2);for(const o of LB)if(o.ring&&o.shown){const d=Math.max(8,2*Math.tan(o.size/60*D2R/2)*pxu);o.ring.style.width=o.ring.style.height=d.toFixed(0)+'px'}fb.hidden=true;return}if(obs){const pxu=(H/2)/Math.tan(camO.fov*D2R/2);for(const o of LB)if(o.ring&&o.shown){const d=Math.max(8,2*Math.tan(o.size/60*D2R/2)*pxu);o.ring.style.width=o.ring.style.height=d.toFixed(0)+'px'}
  if(S.fovSet.show){const fv=fovDeg(),w=2*Math.tan(fv.w*D2R/2)*pxu,h=2*Math.tan(fv.h*D2R/2)*pxu;fb.hidden=false;fb.style.width=w.toFixed(0)+'px';fb.style.height=h.toFixed(0)+'px';fb.style.borderRadius=fv.cam?'2px':'50%';fb.dataset.l=fv.cam?`${nf(fv.w*60,0)}′ × ${nf(fv.h*60,0)}′`:`${nf(fv.w*60,0)}′`;return}}fb.hidden=true}

// ================= geographic coordinates (Google Earth style) =================
function parseOne(str,isLat){let s=String(str).trim();if(!s)return NaN;const hem=(s.match(/[NSEW]/i)||[''])[0].toUpperCase();s=s.replace(/(\d),(\d)/g,'$1.$2');const nums=(s.match(/-?\d+(?:\.\d+)?/g)||[]).map(Number);if(!nums.length)return NaN;
 let v=Math.abs(nums[0])+(nums[1]||0)/60+(nums[2]||0)/3600;if(nums[0]<0||/^\s*-/.test(s)||hem==='S'||hem==='W')v=-v;if(isLat&&(hem==='E'||hem==='W'))return NaN;if(!isLat&&(hem==='N'||hem==='S'))return NaN;return isLat?(Math.abs(v)<=90?v:NaN):(Math.abs(v)<=180?v:NaN)}
function parseCoords(a,b){a=String(a).trim();b=String(b||'').trim();if(!b){const m=a.match(/^(.*?[NS])\s*,?\s*(.*[EW].*)$/i);if(m){a=m[1];b=m[2]}else{const parts=a.split(/\s*;\s*|,\s+|\s+(?=-?\d+(?:[.,]\d+)?\s*$)/).map(x=>x.trim()).filter(Boolean);if(parts.length===2){a=parts[0];b=parts[1]}}}return{lat:parseOne(a,true),lon:parseOne(b,false)}}
function setCoords(){const c=parseCoords($('#cLat').value,$('#cLon').value),hm=parseFloat(String($('#cH').value).replace(',','.'));if(!isFinite(c.lat)||!isFinite(c.lon)){$('#cErr').textContent=t('cBad');return}
 $('#cErr').textContent='';S.lat=c.lat;S.lon=c.lon;S.place='custom';S.hm=isFinite(hm)&&hm>=0?hm:2;S.h=Math.max(S.hm,2)/1000/RE;riseCache='';npKey='';renderChips();$('#coordBox').hidden=true;
 if(S.view==='earth'){EB.tilt.updateMatrixWorld(true);const p=ll2v(S.lat,S.lon,1,V());EB.spin.localToWorld(p);camTo(camB,ctlB,p.multiplyScalar(Math.max(1.6,Math.min(camB.position.length(),3))),V(),1.4)}toast(llTxt(S.lat,S.lon)+' · '+dmsTxt(S.lat,S.lon))}
const dmsTxt=(la,lo)=>{const f=(v,p,n)=>{const a=Math.abs(v),d=Math.floor(a),mf=(a-d)*60,m=Math.floor(mf),s=(mf-m)*60;return`${d}°${String(m).padStart(2,'0')}′${s.toFixed(1).padStart(4,'0')}″${v>=0?p:n}`};return f(la,'N','S')+' '+f(lo,'E','W')};
function cityStep(d){const L2=CITIES.slice().sort((x,y)=>pick(x.n).localeCompare(pick(y.n),L));let i=L2.findIndex(c=>c.id===S.place);i=i<0?(d>0?0:L2.length-1):(i+d+L2.length)%L2.length;cityGo(L2[i].id)}
function cityGo(id){const c=city(id);if(!c)return;setPlace(id,true);$('#cLat').value=String(c.lat);$('#cLon').value=String(c.lon);$('#cErr').textContent='';renderCityBox()}
function renderCityBox(){const s=$('#cCity');if(!s)return;const L2=CITIES.slice().sort((x,y)=>pick(x.n).localeCompare(pick(y.n),L));s.innerHTML=(S.place==='custom'?`<option value="custom" selected>${esc(t('myPlace'))}</option>`:'')+L2.map(c=>`<option value="${c.id}" ${c.id===S.place?'selected':''}>${esc(pick(c.n))} · ${c.lat.toFixed(2)}°, ${c.lon.toFixed(2)}°</option>`).join('')}
$('#cPrev').onclick=()=>cityStep(-1);$('#cNext').onclick=()=>cityStep(1);$('#cCity').onchange=e=>cityGo(e.target.value);
$('#coordBox').addEventListener('keydown',e=>{if(e.target.tagName==='INPUT')return;if(e.key==='ArrowLeft'||e.key==='ArrowUp'){e.preventDefault();cityStep(-1)}else if(e.key==='ArrowRight'||e.key==='ArrowDown'){if(e.target.tagName==='SELECT')return;e.preventDefault();cityStep(1)}});
$('#cSet').onclick=setCoords;$$('#coordBox input').forEach(i=>i.addEventListener('keydown',e=>{if(e.key==='Enter'){e.preventDefault();setCoords()}}));$('#cClose').onclick=()=>$('#coordBox').hidden=true;
document.addEventListener('click',e=>{if(e.target.closest('#coordBtn')){const b=$('#coordBox');b.hidden=!b.hidden;if(!b.hidden){pcKey='';planetCard(S.ms);if(S.view==='system')return;renderCityBox();$('#cLat').value=nf(S.lat,5).replace(/\s/g,'');$('#cLon').value=nf(S.lon,5).replace(/\s/g,'');$('#cH').value=S.hm||2;$('#cLat').focus()}}});
const _sph=new THREE.Sphere(V(),1),_hit=V();let curPend=false,curEv=null;
cv.addEventListener('pointermove',e=>{if(S.view!=='earth')return;curEv=e;if(curPend)return;curPend=true;requestAnimationFrame(()=>{curPend=false;const b=cv.getBoundingClientRect(),ev=curEv;ndc.set((ev.clientX-b.left)/b.width*2-1,-(ev.clientY-b.top)/b.height*2+1);ray.setFromCamera(ndc,camB);
 const c=$('#cur');if(ray.ray.intersectSphere(_sph,_hit)){const p=EB.spin.worldToLocal(_hit.clone()).normalize(),la=Math.asin(clamp(p.y,-1,1))*R2D,lo=Math.atan2(-p.z,p.x)*R2D;c.hidden=false;c.textContent=`${nf(la,4)}°, ${nf(lo,4)}° · ${dmsTxt(la,lo)}`}else c.hidden=true})});
cv.addEventListener('pointerleave',()=>$('#cur').hidden=true);

// ================= precise time =================
function setPrecise(){const d=$('#pDate').value,tm=$('#pTime').value||'00:00:00';if(!d)return;const[y,mo,da]=d.split('-').map(Number),[h,mi,se]=(tm+':00').split(':').map(Number);let ms;
 if(S.tz==='dev')ms=new Date(y,mo-1,da,h,mi,se||0).getTime();else{ms=Date.UTC(y,mo-1,da,h,mi,se||0);if(S.tz==='sol')ms-=S.lon/15*36e5}if(isFinite(ms)){S.ms=ms;S.playing=false;updTime();npKey='';uiTick(true)}}
$('#pSet').onclick=setPrecise;$('#pZone').onchange=e=>{S.tz=e.target.value;try{localStorage.setItem('globus.tz',S.tz)}catch(er){}npKey='';ephKey='';dsoKey='';altKey='';riseCache='';uiTick(true)};
function fillPrecise(){const a=document.activeElement;if(a&&(a.id==='pDate'||a.id==='pTime'))return;let d;const p2=n=>String(n).padStart(2,'0');
 if(S.tz==='dev'){d=new Date(S.ms);$('#pDate').value=`${d.getFullYear()}-${p2(d.getMonth()+1)}-${p2(d.getDate())}`;$('#pTime').value=`${p2(d.getHours())}:${p2(d.getMinutes())}:${p2(d.getSeconds())}`}
 else{d=new Date(S.ms+(S.tz==='sol'?S.lon/15*36e5:0));$('#pDate').value=`${d.getUTCFullYear()}-${p2(d.getUTCMonth()+1)}-${p2(d.getUTCDate())}`;$('#pTime').value=`${p2(d.getUTCHours())}:${p2(d.getUTCMinutes())}:${p2(d.getUTCSeconds())}`}
 const lst=n360(gmst(S.ms)+S.lon);$('#timeT').innerHTML=row('UTC',new Date(S.ms).toISOString().replace('T',' ').slice(0,19))+row(t('jd'),nf(dJ(S.ms)+2451545,5))+row('ΔT (TT − UT)',nf(deltaT(S.ms),1)+' s')+row(t('lst'),hms(lst,1))}

// ================= eclipse finder =================
let FOUND=null,findFrom=null;
function doFind(solar,dir){const start=findFrom&&FOUND&&FOUND.solar===solar?FOUND.ms+dir*864e5:S.ms;const e=findEclipse(start,solar,dir);FOUND=e;findFrom=1;const o=$('#findOut');if(!e){o.innerHTML=esc(t('noneW'));return}
 o.innerHTML=`<div class="card"><h3>${esc(t(solar?'solarEcl':'lunarEcl'))} · ${esc(t(e.kind))}</h3><p>${esc(fT(e.ms,{dateStyle:'long',timeStyle:'medium'}))}<br><small>${solar?'γ = '+nf(e.g,4):esc(t('umbMag'))+' = '+nf(Math.max(e.mag,0),3)}</small></p><button class="act" id="findShow">${esc(t('show'))}</button></div>`;
 $('#findShow').onclick=()=>{closeDemo();$('#panel').classList.remove('open');present(eclSteps([solar?'s':'l',e.ms,e.kind,'']))}}
document.addEventListener('click',e=>{const b=e.target.closest('[data-find]');if(!b)return;const[s,d]=b.dataset.find.split(',');if(!FOUND||FOUND.solar!==(s==='s'))findFrom=null;doFind(s==='s',+d)});

// ================= astro photo viewer =================
const PV={img:null,w:0,h:0,ch:[],hdr:[],st:'asinh',b:0,wt:1,g:1,inv:false,pal:'gray',zoom:1,ox:0,oy:0,name:''};const pvCv=$('#pvCv'),pvX=pvCv.getContext('2d'),pvOff=document.createElement('canvas');
const PALS={gray:v=>[v,v,v],heat:v=>[Math.min(1,v*3),clamp(v*3-1,0,1),clamp(v*3-2,0,1)],cool:v=>[v*v,v,Math.sqrt(v)],rainbow:v=>{const h=(1-v)*240/60,c=1,x=1-Math.abs(h%2-1);const a=h<1?[c,x,0]:h<2?[x,c,0]:h<3?[0,c,x]:[0,x,c];return a.map(q=>q*Math.min(1,v*4))}};
function parseFITS(buf){const u8=new Uint8Array(buf),hdr={},cards=[];let off=0,done=false;while(off<u8.length&&!done){for(let i=0;i<36;i++){const c=String.fromCharCode.apply(null,u8.subarray(off+i*80,off+i*80+80));const k=c.slice(0,8).trim();if(k==='END'){done=true;break}if(c.trim())cards.push(c.trimEnd());if(c[8]==='='){let v=c.slice(10).split('/')[0].trim();v=v.startsWith("'")?v.replace(/^'|'\s*$/g,'').trim():Number(v);hdr[k]=v}}off+=2880}
 const bp=hdr.BITPIX,w=hdr.NAXIS1,h=hdr.NAXIS2;if(!bp||!w||!h)throw new Error('FITS');const nc=hdr.NAXIS>=3&&hdr.NAXIS3>=3?3:1,bz=hdr.BZERO||0,bs=hdr.BSCALE||1,dv=new DataView(buf,off),bpp=Math.abs(bp)/8,n=w*h,ch=[];
 for(let c=0;c<nc;c++){const a=new Float32Array(n);for(let y=0;y<h;y++)for(let x=0;x<w;x++){const i=y*w+x,o=(c*n+i)*bpp;if(o+bpp>dv.byteLength)break;let v=bp===8?dv.getUint8(o):bp===16?dv.getInt16(o):bp===32?dv.getInt32(o):bp===-32?dv.getFloat32(o):dv.getFloat64(o);a[(h-1-y)*w+x]=bz+bs*v}ch.push(a)}return{w,h,ch,hdr:cards}}
function pvSet(w,h,ch,hdr,name){let k=1;while(w/k*h/k>4.2e6)k++;if(k>1){const W2=Math.floor(w/k),H2=Math.floor(h/k);ch=ch.map(a=>{const o=new Float32Array(W2*H2);for(let y=0;y<H2;y++)for(let x=0;x<W2;x++){let s=0;for(let j=0;j<k;j++)for(let i=0;i<k;i++)s+=a[(y*k+j)*w+x*k+i];o[y*W2+x]=s/(k*k)}return o});w=W2;h=H2}
 let mn=Infinity,mx=-Infinity;for(const a of ch)for(let i=0;i<a.length;i++){const v=a[i];if(v===v){if(v<mn)mn=v;if(v>mx)mx=v}}const sp=mx-mn||1;for(const a of ch)for(let i=0;i<a.length;i++){const v=a[i];a[i]=v===v?(v-mn)/sp:0}
 Object.assign(PV,{w,h,ch,hdr:hdr||[],name,raw:[mn,mx]});pvStats();pvAuto();pvOpen()}
function pvLum(){const n=PV.w*PV.h,L0=new Float32Array(n);if(PV.ch.length===1)return PV.ch[0];for(let i=0;i<n;i++)L0[i]=(PV.ch[0][i]+PV.ch[1][i]+PV.ch[2][i])/3;return L0}
function pvStats(){const L0=pvLum(),n=L0.length,step=Math.max(1,Math.floor(n/200000)),smp=[];let s=0,s2=0,c=0;for(let i=0;i<n;i+=step){const v=L0[i];smp.push(v);s+=v;s2+=v*v;c++}smp.sort((a,b)=>a-b);
 const q=p=>smp[Math.min(smp.length-1,Math.floor(p*smp.length))],med=q(.5),mad=(()=>{const d=smp.map(v=>Math.abs(v-med)).sort((a,b)=>a-b);return d[Math.floor(d.length/2)]})();PV.stat={min:smp[0],max:smp[smp.length-1],mean:s/c,med,std:Math.sqrt(Math.max(0,s2/c-(s/c)**2)),mad,q:q};
 const hist=new Uint32Array(256);for(const v of smp)hist[Math.min(255,Math.floor(v*256))]++;PV.hist=hist}
function pvAuto(){const st=PV.stat;PV.b=clamp(st.med-2.8*1.4826*st.mad,0,.99);PV.wt=clamp(Math.max(st.q(.9995),PV.b+.01),PV.b+.005,1);PV.st='asinh';PV.g=1;pvSync();pvRender()}
const STF={lin:v=>v,sqrt:v=>Math.sqrt(v),log:v=>Math.log(1+1000*v)/Math.log(1001),asinh:v=>Math.asinh(40*v)/Math.asinh(40)};
function pvRender(){const{w,h,ch}=PV;if(!w)return;pvOff.width=w;pvOff.height=h;const ctx=pvOff.getContext('2d'),im=ctx.createImageData(w,h),d=im.data,f=STF[PV.st],pal=PALS[PV.pal],lut=new Float32Array(1024),rng0=PV.wt-PV.b||1e-6;
 for(let i=0;i<1024;i++){let v=clamp((i/1023-PV.b)/rng0,0,1);v=f(v);if(PV.g!==1)v=Math.pow(v,1/PV.g);if(PV.inv)v=1-v;lut[i]=v}const col=ch.length===3&&PV.pal==='gray';
 for(let i=0,n=w*h;i<n;i++){const k=i*4;if(col){d[k]=lut[ch[0][i]*1023|0]*255;d[k+1]=lut[ch[1][i]*1023|0]*255;d[k+2]=lut[ch[2][i]*1023|0]*255}else{const v=lut[(ch.length===3?(ch[0][i]+ch[1][i]+ch[2][i])/3:ch[0][i])*1023|0],c=pal(v);d[k]=c[0]*255;d[k+1]=c[1]*255;d[k+2]=c[2]*255}d[k+3]=255}
 ctx.putImageData(im,0,0);pvDraw();pvHist()}
function pvFit(){const W0=pvCv.clientWidth,H0=pvCv.clientHeight;PV.zoom=Math.min(W0/PV.w,H0/PV.h);PV.ox=(W0-PV.w*PV.zoom)/2;PV.oy=(H0-PV.h*PV.zoom)/2;pvDraw()}
function pvDraw(){const W0=pvCv.clientWidth,H0=pvCv.clientHeight,pr=Math.min(devicePixelRatio||1,2);if(pvCv.width!==Math.round(W0*pr)){pvCv.width=Math.round(W0*pr);pvCv.height=Math.round(H0*pr)}pvX.setTransform(pr,0,0,pr,0,0);pvX.fillStyle='#000';pvX.fillRect(0,0,W0,H0);pvX.imageSmoothingEnabled=PV.zoom<2;pvX.drawImage(pvOff,PV.ox,PV.oy,PV.w*PV.zoom,PV.h*PV.zoom)}
function pvHist(){const c=$('#pvHist'),w=c.clientWidth,h=c.clientHeight;if(!w||!PV.hist)return;c.width=w;c.height=h;const x=c.getContext('2d');x.fillStyle='#0a0f1c';x.fillRect(0,0,w,h);const mx=Math.log(1+Math.max(...PV.hist));x.fillStyle='#9fb7d9';for(let i=0;i<256;i++){const v=Math.log(1+PV.hist[i])/mx*h;x.fillRect(i/256*w,h-v,w/256+.5,v)}
 x.fillStyle='#ffb547';x.fillRect(PV.b*w-1,0,2,h);x.fillStyle='#5ed39a';x.fillRect(PV.wt*w-1,0,2,h)}
function pvSync(){$('#pvSt').value=PV.st;$('#pvB').value=PV.b;$('#pvW').value=PV.wt;$('#pvG').value=PV.g;$('#pvInv').checked=PV.inv;$('#pvPal').value=PV.pal;$('#pvGO').textContent=nf(PV.g,2);
 const s=PV.stat,r=PV.raw,sc=v=>nf(r[0]+v*(r[1]-r[0]),r[1]-r[0]>100?0:4);$('#pvStats').innerHTML=row(t('sSize'),`${PV.w} × ${PV.h}${PV.ch.length===3?' RGB':''}`)+row(t('sMin'),sc(s.min))+row(t('sMax'),sc(s.max))+row(t('sMean'),sc(s.mean))+row(t('sMedian'),sc(s.med))+row(t('sStd'),nf(s.std*(r[1]-r[0]),r[1]-r[0]>100?1:5));
 $('#pvHdrW').hidden=!PV.hdr.length;$('#pvHdr').textContent=PV.hdr.join('\n')}
function pvOpen(){$('#pv').hidden=false;$('#pvT').textContent=PV.name;requestAnimationFrame(()=>{pvFit();pvHist()})}
$('#pvClose').onclick=()=>$('#pv').hidden=true;
$('#pvSt').onchange=e=>{PV.st=e.target.value;pvRender()};$('#pvPal').onchange=e=>{PV.pal=e.target.value;pvRender()};$('#pvInv').onchange=e=>{PV.inv=e.target.checked;pvRender()};
for(const[id,k]of[['#pvB','b'],['#pvW','wt'],['#pvG','g']])$(id).addEventListener('input',e=>{PV[k]=+e.target.value;if(PV.wt<=PV.b+.002){if(k==='b')PV.wt=Math.min(1,PV.b+.002);else PV.b=Math.max(0,PV.wt-.002)}$('#pvGO').textContent=nf(PV.g,2);pvRender()});
$('#pvAuto').onclick=pvAuto;$('#pvFit').onclick=pvFit;$('#pvZi').onclick=()=>pvZoom(1.5);$('#pvZo').onclick=()=>pvZoom(1/1.5);
function pvZoom(f,cx,cy){const W0=pvCv.clientWidth,H0=pvCv.clientHeight;cx=cx==null?W0/2:cx;cy=cy==null?H0/2:cy;PV.ox=cx-(cx-PV.ox)*f;PV.oy=cy-(cy-PV.oy)*f;PV.zoom*=f;pvDraw()}
pvCv.addEventListener('wheel',e=>{e.preventDefault();const b=pvCv.getBoundingClientRect();pvZoom(Math.exp(-e.deltaY*.0015),e.clientX-b.left,e.clientY-b.top)},{passive:false});
let pvDrag=null;pvCv.addEventListener('pointerdown',e=>{pvDrag={x:e.clientX,y:e.clientY,ox:PV.ox,oy:PV.oy};pvCv.setPointerCapture(e.pointerId)});
pvCv.addEventListener('pointermove',e=>{const b=pvCv.getBoundingClientRect();if(pvDrag){PV.ox=pvDrag.ox+e.clientX-pvDrag.x;PV.oy=pvDrag.oy+e.clientY-pvDrag.y;pvDraw()}const x=Math.floor((e.clientX-b.left-PV.ox)/PV.zoom),y=Math.floor((e.clientY-b.top-PV.oy)/PV.zoom);
 if(x>=0&&y>=0&&x<PV.w&&y<PV.h){const r=PV.raw,i=y*PV.w+x,v=PV.ch.map(a=>nf(r[0]+a[i]*(r[1]-r[0]),r[1]-r[0]>100?0:3));$('#pvPix').textContent=`x ${x} · y ${y} · ${v.join(' / ')}`}});
pvCv.addEventListener('pointerup',()=>pvDrag=null);
function pvLoadFile(f){if(!f)return;const r=new FileReader(),isF=/\.(fits?|fts)$/i.test(f.name);r.onerror=()=>toast(t('photoErr'));
 r.onload=()=>{try{if(isF){const o=parseFITS(r.result);pvSet(o.w,o.h,o.ch,o.hdr,f.name)}else{const img=new Image();img.onload=()=>{const c=document.createElement('canvas');let w=img.naturalWidth,h=img.naturalHeight;const k=Math.min(1,Math.sqrt(4.2e6/(w*h)));w=Math.round(w*k);h=Math.round(h*k);c.width=w;c.height=h;const x=c.getContext('2d');x.drawImage(img,0,0,w,h);const d=x.getImageData(0,0,w,h).data,ch=[0,1,2].map(()=>new Float32Array(w*h));for(let i=0;i<w*h;i++){ch[0][i]=d[i*4];ch[1][i]=d[i*4+1];ch[2][i]=d[i*4+2]}pvSet(w,h,ch,[],f.name);URL.revokeObjectURL(img.src)};img.onerror=()=>toast(t('photoErr'));img.src=URL.createObjectURL(f)}}catch(e){toast(t('photoErr'))}};
 if(isF)r.readAsArrayBuffer(f);else r.onload();}
$('#pvFile').onchange=e=>pvLoadFile(e.target.files[0]);
const dz=$('#pvDrop');dz.addEventListener('dragover',e=>{e.preventDefault();dz.classList.add('over')});dz.addEventListener('dragleave',()=>dz.classList.remove('over'));dz.addEventListener('drop',e=>{e.preventDefault();dz.classList.remove('over');pvLoadFile(e.dataTransfer.files[0])});
$('#pvDemo').onclick=()=>{const w=1200,h=800,r=rng(77),n=makeNoise(5,6,4,5),ch=[0,1,2].map(()=>new Float32Array(w*h));
 for(let y=0;y<h;y++)for(let x=0;x<w;x++){const i=y*w+x,u=x/w,v=y/h,neb=Math.max(0,n(u,v)-.45)*Math.exp(-((u-.3)**2+(v-.6)**2)*6)*.05,gx=(u-.72)/.11,gy=(v-.35)/.05,ga=Math.exp(-Math.sqrt(gx*gx+gy*gy)*2.2)*.06,bg=.02+.004*u+(r()-.5)*.004;
  ch[0][i]=bg+neb*1.2+ga;ch[1][i]=bg+neb*.35+ga*.9;ch[2][i]=bg+neb*.5+ga*.8}
 for(let s=0;s<1800;s++){const x0=r()*w,y0=r()*h,f=Math.pow(r(),6)*.9+.003,sg=.9+f*3,tc=r();for(let y=Math.max(0,Math.floor(y0-4*sg));y<Math.min(h,y0+4*sg);y++)for(let x=Math.max(0,Math.floor(x0-4*sg));x<Math.min(w,x0+4*sg);x++){const e=f*Math.exp(-((x-x0)**2+(y-y0)**2)/(2*sg*sg)),i=y*w+x;ch[0][i]+=e*(.9+.2*tc);ch[1][i]+=e;ch[2][i]+=e*(1.1-.2*tc)}}
 pvSet(w,h,ch,[],t('synthLbl'))};

// ================= sight lines (Solar System) & Sun–planet arcs (sky) =================
S.fish='off';S.links=[];
const SLK=()=>PL.filter(p=>!p.dwarf||S.fx.dwarf).map(p=>p.k);const LKEYS=()=>['sun',...SLK(),'moon'];
const posA=k=>k==='sun'?sunA.position:k==='moon'?MA.grp.position:PA[k].pos,visA=k=>k==='sun'?true:k==='moon'?MA.grp.visible:PA[k].grp.visible;
const linkG=new THREE.Group();SA.add(linkG);const LMAX=12,LINKS=[];
const LCOL=['#7ef0c0','#ffd27a','#ff8a80','#8fb6ff','#e6a0ff','#a0ffa0','#ffb547','#80e0ff','#ff80c0','#d0d0d0','#c0ff60','#ffa0a0'];
for(let i=0;i<LMAX;i++){const l=new THREE.Line(new THREE.BufferGeometry().setFromPoints([V(),V()]),lineMat(0x7ef0c0,.95));l.frustumCulled=false;l.visible=false;linkG.add(l);const o={l,mid:V(),txt:''};LINKS.push(o);o.lb=addLabel('A','sight nodot',()=>o.txt,v=>v.copy(o.mid),{vis:()=>S.view==='system'&&o.l.visible})}
const sightTargets=from=>{const s=new Set();for(const[a,b]of S.links){if(a===from&&b!=='sun'&&b!=='moon')s.add(b);if(b===from&&a!=='sun'&&a!=='moon')s.add(a)}if(!s.size)for(const[a,b]of S.links)for(const k of[a,b])if(k!==from&&k!=='sun'&&k!=='moon')s.add(k);return[...s]};
function updSight(ms){const on=S.view==='system'&&S.links.length>0;linkG.visible=on;LINKS.forEach((o,i)=>{const L=S.links[i];const vis=on&&!!L&&L[0]!==L[1]&&visA(L[0])&&visA(L[1]);o.l.visible=vis;if(!vis)return;
 const A=posA(L[0]),B=posA(L[1]),pa=o.l.geometry.attributes.position;pa.setXYZ(0,A.x,A.y,A.z);pa.setXYZ(1,B.x,B.y,B.z);pa.needsUpdate=true;o.l.material.color.set(L[2]||LCOL[i%LCOL.length]);o.mid.copy(A).lerp(B,.5);
 const FA=bodyAU(L[0],ms),FB=bodyAU(L[1],ms),d=Math.hypot(FB[0]-FA[0],FB[1]-FA[1],FB[2]-FA[2]);o.txt=`${t(L[0])} — ${t(L[1])}: ${d<.02?nf(d*AU,0)+' km':nf(d,3)+' AU'} · ${nf(d*AU/CKMS/60,d<.02?3:1)} ${t('lightMin')}`})}
const ARC_N=48,arcLine=()=>{const l=new THREE.Line(new THREE.BufferGeometry().setFromPoints(Array.from({length:ARC_N+1},()=>V())),lineMat(0xffd27a,.85));l.frustumCulled=false;return l};
const arcGB=new THREE.Group(),arcGP=new THREE.Group();SB.add(arcGB);SP.add(arcGP);const arcsB={},arcsP={};
for(const p of SKY.list){arcsB[p.k]={l:arcLine(),mid:V(),txt:''};arcGB.add(arcsB[p.k].l)}for(const b of PB){arcsP[b.k]={l:arcLine(),mid:V(),txt:''};arcGP.add(arcsP[b.k].l)}
const _a1=V();
function setArc(o,a,b,R0){const om=Math.acos(clamp(a.dot(b),-1,1)),pa=o.l.geometry.attributes.position;for(let i=0;i<=ARC_N;i++){const f=i/ARC_N,s1=om<1e-4?1-f:Math.sin((1-f)*om)/Math.sin(om),s2=om<1e-4?f:Math.sin(f*om)/Math.sin(om);_a1.copy(a).multiplyScalar(s1).addScaledVector(b,s2).normalize().multiplyScalar(R0);pa.setXYZ(i,_a1.x,_a1.y,_a1.z)}pa.needsUpdate=true;o.mid.copy(a).add(b).normalize().multiplyScalar(R0);return om*R2D}
function updArcsB(){const on=!!S.fx.sunArc&&S.view==='observer';arcGB.visible=on;if(!on)return;arcGB.position.copy(camO.position);const tg=sightTargets('earth');
 SKY.list.forEach((p,i)=>{const o=arcsB[p.k],vis=tg.includes(p.k);o.l.visible=vis;if(!vis)return;const el=setArc(o,sunDirB,SKY.rel[i].clone().normalize(),1.45e4);o.txt=`${t(p.k)}: ${nf(el,1)}° ${t('fromSun')}`})}
function updArcsP(){const on=!!S.fx.sunArc;arcGP.visible=on;if(!on)return;const tg=sightTargets(S.pk);
 PB.forEach(b=>{const o=arcsP[b.k],vis=tg.includes(b.k)&&b.k!==S.pk;o.l.visible=vis;if(!vis)return;const el=setArc(o,PFR.sun,b.dir,1.45e4);o.txt=`${t(b.k)}: ${nf(el,1)}° ${t('fromSun')}`})}
for(const p of SKY.list){const o=arcsB[p.k];o.lb=addLabel('B','sight nodot',()=>o.txt,v=>v.copy(o.mid).add(arcGB.position),{vis:()=>S.view==='observer'&&!!S.fx.sunArc&&o.l.visible})}
for(const b of PB){const o=arcsP[b.k];o.lb=addLabel('P','sight nodot',()=>o.txt,v=>v.copy(o.mid),{vis:()=>S.view==='planet'&&!!S.fx.sunArc&&o.l.visible})}
function refreshSightLabels(){{const n=placeName();if(pinLb.el.textContent!==n)pinLb.el.textContent=n;pinLb.el.classList.toggle('custom',S.place==='custom')}for(const o of[...LINKS,...Object.values(arcsB),...Object.values(arcsP)])if(o.lb&&o.lb.shown)o.lb.el.textContent=o.txt}
function renderSightUI(){const opts=sel=>LKEYS().map(k=>`<option value="${k}" ${k===sel?'selected':''}>${esc(t(k))}</option>`).join('');
 $('#linkList').innerHTML=S.links.length?S.links.map((L,i)=>`<div class="lk" data-i="${i}"><select class="sel" data-p="0" aria-label="${esc(t('lineFrom'))}">${opts(L[0])}</select><select class="sel" data-p="1" aria-label="${esc(t('lineTo'))}">${opts(L[1])}</select><input type="color" value="${L[2]||LCOL[i%LCOL.length]}" aria-label="color"><button class="x" aria-label="${esc(t('linkDel'))}">✕</button></div>`).join(''):`<p class="mut">${esc(t('linkNone'))}</p>`}
$('#linkList').addEventListener('change',e=>{const r=e.target.closest('.lk');if(!r)return;const L=S.links[+r.dataset.i];if(e.target.type==='color')L[2]=e.target.value;else L[+e.target.dataset.p]=e.target.value;if(S.view!=='system'&&!S.fx.sunArc)goView('system')});
$('#linkList').addEventListener('click',e=>{const b=e.target.closest('.x');if(!b)return;S.links.splice(+b.closest('.lk').dataset.i,1);renderSightUI()});
$('#linkAdd').onclick=()=>{if(S.links.length>=LMAX)return toast(t('linkMax'));const ks=LKEYS(),n=S.links.length,a0=n?S.links[n-1][1]:'earth';S.links.push([a0,ks[(ks.indexOf(a0)+1)%ks.length]]);renderSightUI();if(S.view!=='system'&&!S.fx.sunArc)goView('system')};
$('#linkClear').onclick=()=>{S.links=[];renderSightUI()};

// ================= whole-horizon view: fisheye & 360° panorama =================
const fishRT=new THREE.WebGLCubeRenderTarget(BIG?1024:512),cubeCam=new THREE.CubeCamera(2e-5,4e4,fishRT);
const fishScene=new THREE.Scene(),fishCam=new THREE.OrthographicCamera(-1,1,1,-1,0,1);
const fishMat=new THREE.ShaderMaterial({uniforms:{env:{value:fishRT.texture},up:{value:V()},north:{value:V()},east:{value:V()},sc:{value:new THREE.Vector2(1,1)},mode:{value:1},az0:{value:0}},depthTest:false,depthWrite:false,
 vertexShader:`varying vec2 vUv;void main(){vUv=uv;gl_Position=vec4(position.xy,0.,1.);}`,
 fragmentShader:`uniform samplerCube env;uniform vec3 up;uniform vec3 north;uniform vec3 east;uniform vec2 sc;uniform float mode;uniform float az0;varying vec2 vUv;
 void main(){float alt,az;if(mode<1.5){vec2 p=(vUv*2.-1.)*sc;float r=length(p)/.96;if(r>1.){float e=smoothstep(1.,1.012,r);gl_FragColor=vec4(vec3(.03,.04,.07)*e,1.);return;}alt=(1.-r)*1.5707963;az=atan(-p.x,p.y);}
 else{az=az0+(vUv.x-.5)*6.2831853;alt=-.35+vUv.y*(1.5707963+.35);}
 vec3 d=north*cos(alt)*cos(az)+east*cos(alt)*sin(az)+up*sin(alt);gl_FragColor=textureCube(env,d);}`});
const fishQ=new THREE.Mesh(new THREE.PlaneGeometry(2,2),fishMat);fishQ.frustumCulled=false;fishScene.add(fishQ);
function renderFish(scene,pos,F){cubeCam.position.copy(pos);cubeCam.update(R,scene);const u=fishMat.uniforms,m=Math.min(W,H);u.up.value.copy(F.up);u.north.value.copy(F.north);u.east.value.copy(F.east);u.sc.value.set(W/m,H/m);u.mode.value=S.fish==='pano'?2:1;u.az0.value=(S.view==='planet'?S.paz:S.az)*D2R;R.render(fishScene,fishCam);PROJ={pos:pos.clone(),up:F.up.clone(),north:F.north.clone(),east:F.east.clone()}}
const fishChip=()=>`<label class="chip"><span class="sr">${esc(t('viewMode'))}</span><select id="fishSel"><option value="off" ${S.fish==='off'?'selected':''}>${esc(t('viewMode'))}: ${esc(t('vmNormal'))}</option><option value="fish" ${S.fish==='fish'?'selected':''}>${esc(t('vmFish'))}</option><option value="pano" ${S.fish==='pano'?'selected':''}>${esc(t('vmPano'))}</option></select></label>`;
function bindFish(){const f=$('#fishSel');if(f)f.onchange=()=>{S.fish=f.value;if(S.fish!=='off')toast(t(S.fish==='fish'?'fishTxt':'panoTxt'))}}

// ================= moon phase drawing =================
const phCv=$('#phaseCv'),phX=phCv.getContext('2d'),mImg=moonCv.getContext('2d').getImageData(0,0,1024,512).data;
let phImg=null;
function drawPhase(E,south){const W=phCv.width,r=W/2-4;if(!phImg)phImg=phX.createImageData(W,W);const d=phImg.data,sx=Math.sin(E*D2R)*(south?-1:1),sz=-Math.cos(E*D2R);
 for(let j=0;j<W;j++)for(let i=0;i<W;i++){const k=(j*W+i)*4,x=(i-W/2+.5)/r,y=-(j-W/2+.5)/r,q=x*x+y*y;if(q>1){d[k+3]=0;continue}
  const z=Math.sqrt(1-q),lat=Math.asin(y),lon=Math.atan2(x,z);const u=Math.floor((lon/TAU+.5)*1023),v=Math.floor((.5-lat/Math.PI)*511),ti=(v*1024+u)*4;
  const mu=x*sx+z*sz,l=clamp(mu*1.4+.05,0,1)*1+.035,e=q>.97?(1-q)/.03:1;d[k]=mImg[ti]*l;d[k+1]=mImg[ti+1]*l;d[k+2]=mImg[ti+2]*l*1.03;d[k+3]=255*Math.min(1,e*2)}
 phX.putImageData(phImg,0,0)}
const dg=$('#diagCv'),dgx=dg.getContext('2d');
function drawDiag(E){const w=dg.clientWidth||300,pr=Math.min(devicePixelRatio||1,2);if(dg.width!==Math.round(w*pr)){dg.width=Math.round(w*pr);dg.height=Math.round(w*pr)}
 const x=dgx;x.setTransform(pr,0,0,pr,0,0);x.clearRect(0,0,w,w);const c=w/2,R0=w*.3,mr=w*.042;
 x.strokeStyle='rgba(255,190,90,.35)';x.lineWidth=1;for(let i=-4;i<=4;i++){const y=c+i*w*.1;x.beginPath();x.moveTo(4,y);x.lineTo(w*.14,y);x.stroke();x.beginPath();x.moveTo(w*.14,y);x.lineTo(w*.12,y-3);x.moveTo(w*.14,y);x.lineTo(w*.12,y+3);x.stroke()}
 x.fillStyle='rgba(255,181,71,.9)';x.font=`600 ${Math.max(11,w*.04)}px Inter,sans-serif`;x.fillText(t('sun'),4,16);
 x.strokeStyle='rgba(160,185,220,.35)';x.setLineDash([3,4]);x.beginPath();x.arc(c,c,R0,0,TAU);x.stroke();x.setLineDash([]);
 const eg=x.createRadialGradient(c-6,c,2,c,c,w*.07);eg.addColorStop(0,'#5fa8ff');eg.addColorStop(1,'#123a75');x.fillStyle=eg;x.beginPath();x.arc(c,c,w*.065,0,TAU);x.fill();
 x.fillStyle='rgba(0,0,10,.65)';x.beginPath();x.arc(c,c,w*.065,-Math.PI/2,Math.PI/2);x.fill();
 for(let i=0;i<8;i++){const a=Math.PI+i*Math.PI/4,mx=c+Math.cos(a)*R0,my=c-Math.sin(a)*R0;x.fillStyle='#2b2f38';x.beginPath();x.arc(mx,my,mr,0,TAU);x.fill();x.fillStyle='#d9dce2';x.beginPath();x.arc(mx,my,mr,Math.PI/2,Math.PI*1.5);x.fill();
  const ox=c+Math.cos(a)*(R0+w*.12),oy=c-Math.sin(a)*(R0+w*.12);drawMini(x,ox,oy,mr*.85,i*45)}
 const a=Math.PI+E*D2R,mx=c+Math.cos(a)*R0,my=c-Math.sin(a)*R0;x.strokeStyle='#ffb547';x.lineWidth=2.5;x.beginPath();x.arc(mx,my,mr+5,0,TAU);x.stroke();
 x.fillStyle='#2b2f38';x.beginPath();x.arc(mx,my,mr,0,TAU);x.fill();x.fillStyle='#fff';x.beginPath();x.arc(mx,my,mr,Math.PI/2,Math.PI*1.5);x.fill();
 x.fillStyle='rgba(255,255,255,.55)';x.font=`${Math.max(10,w*.034)}px Inter,sans-serif`;x.textAlign='center';x.fillText(t('earth'),c,c+w*.1);x.textAlign='left'}
function drawMini(x,cx,cy,r,E){x.fillStyle='#22252c';x.beginPath();x.arc(cx,cy,r,0,TAU);x.fill();const k=Math.cos(E*D2R);x.fillStyle='#e8e9ec';x.beginPath();
 if(E<=180){x.arc(cx,cy,r,-Math.PI/2,Math.PI/2);x.ellipse(cx,cy,Math.abs(k)*r,r,0,Math.PI/2,-Math.PI/2,k>0)}else{x.arc(cx,cy,r,Math.PI/2,Math.PI*1.5);x.ellipse(cx,cy,Math.abs(k)*r,r,0,-Math.PI/2,Math.PI/2,k>0)}x.fill()}
let dragD=false;function diagPt(e){const b=dg.getBoundingClientRect(),x=e.clientX-b.left-b.width/2,y=-(e.clientY-b.top-b.height/2);const a=Math.atan2(y,x)*R2D;S.manual=true;mMan.checked=true;S.elong=Math.round(n360(a-180));mEl.value=S.elong}
dg.addEventListener('pointerdown',e=>{dragD=true;dg.setPointerCapture(e.pointerId);diagPt(e)});dg.addEventListener('pointermove',e=>{if(dragD)diagPt(e)});dg.addEventListener('pointerup',()=>dragD=false);

// ================= day-length chart =================
const dayCv=$('#dayCv'),dcx=dayCv.getContext('2d');let dayKey='';
function drawDayChart(){const w=dayCv.clientWidth,h=dayCv.clientHeight;if(!w)return;const y0=new Date(S.ms).getUTCFullYear(),key=[w,h,S.seaLat,y0,Math.floor(S.ms/864e5),L].join();if(key===dayKey)return;dayKey=key;
 const pr=Math.min(devicePixelRatio||1,2);dayCv.width=w*pr;dayCv.height=h*pr;const x=dcx;x.setTransform(pr,0,0,pr,0,0);x.clearRect(0,0,w,h);
 const l=30,r=8,tp=8,b=22,W=w-l-r,H=h-tp-b;x.font='11px Inter,sans-serif';x.fillStyle='#9aa6bd';x.strokeStyle='rgba(255,255,255,.08)';
 for(const v of[0,6,12,18,24]){const y=tp+H-(v/24)*H;x.beginPath();x.moveTo(l,y);x.lineTo(l+W,y);x.stroke();x.fillText(v+' h',2,y+4)}
 const t0=Date.UTC(y0,0,1),N=365;for(let m=0;m<12;m+=2){const xm=l+W*(Date.UTC(y0,m,15)-t0)/(N*864e5);x.fillText(fdate(Date.UTC(y0,m,15),{month:'short',timeZone:'UTC'}),xm-10,h-6)}
 x.beginPath();for(let i=0;i<=N;i++){const di=dayInfo(S.seaLat,declAt(t0+i*864e5+432e5)),X=l+W*i/N,Yv=tp+H-(di.len/24)*H;i?x.lineTo(X,Yv):x.moveTo(X,Yv)}
 x.strokeStyle='#ffb547';x.lineWidth=2;x.stroke();x.lineTo(l+W,tp+H);x.lineTo(l,tp+H);x.fillStyle='rgba(255,181,71,.12)';x.fill();
 const ci=(S.ms-t0)/864e5;if(ci>=0&&ci<=366){const X=l+W*ci/N,di=dayInfo(S.seaLat,declAt(S.ms));x.fillStyle='#fff';x.beginPath();x.arc(X,tp+H-(di.len/24)*H,4,0,TAU);x.fill()}}
new ResizeObserver(()=>{dayKey='';drawDayChart()}).observe(dayCv);

// ================= periodic UI =================
let phCache='',riseCache='',RS={},lastUi=0;
const row=(a,b)=>`<tr><td>${esc(a)}</td><td>${esc(b)}</td></tr>`;
const llTxt=(la,lo)=>`${nf(Math.abs(la),1)}°${la>=0?'N':'S'}, ${nf(Math.abs(lo),1)}°${lo>=0?'E':'W'}`;
let pcKey='';
function planetCard(ms){const el=$('#cPlanet'),sys=S.view==='system',k=S.focus;$('#cEarth').hidden=sys;el.hidden=!sys;if(!sys)return;if(!k){if(pcKey!=='none'+L){pcKey='none'+L;el.innerHTML=`<p class="note">${esc(t('hintSystem'))}</p>`}return}const key=k+L+Math.floor(ms/864e5);if(key===pcKey)return;pcKey=key;
 const E=helio(PL[2],ms),dE=xyz=>Math.hypot(xyz[0]-E[0],xyz[1]-E[1],xyz[2]-E[2]),au=r=>`${nf(r,3)} AU (${nf(r*AU/1e6)} mln km)`,GMS=1.32712440018e11;let rows,title=t(k),fact=t('pf_'+k);
 if(k==='sun')rows=[[t('pDiam'),nf(1392700)+' km'],[t('pFromEarth'),au(Math.hypot(...E))],[t('pDayLen'),'≈ 25 '+t('days')],[t('pGrav'),'274 m/s²']];
 else if(k==='halley'){const xyz=halleyXYZ(ms),r=Math.hypot(...xyz);let np=HAL.tp;while(np<ms)np+=HAL.P;
  rows=[[t('pPeriod'),`${nf(HAL.P/864e5/365.25,1)} ${t('years')}`],[t('pPeri'),au(HAL.a*(1-HAL.e))],[t('pDist'),au(r)],[t('pFromEarth'),au(dE(xyz))],[t('pNextPeri'),fdate(np,{year:'numeric',month:'long'})]]}
 else if(PA[k]){const p=PL.find(q=>q.k===k),xyz=helio(p,ms),r=Math.hypot(...xyz),a=p.el[0],yd=365.25*Math.pow(a,1.5),rh=Math.abs(p.rot),v=Math.sqrt(GMS*(2/(r*AU)-1/(a*AU)));
  rows=[[t('pDiam'),nf(2*p.rkm)+' km'],[t('pDist'),au(r)],...(k!=='earth'?[[t('pFromEarth'),au(dE(xyz))]]:[]),[t('pSpeed'),nf(v,1)+' km/s'],[t('pYear'),yd<800?`${nf(yd)} ${t('days')}`:`${nf(yd/365.25,1)} ${t('years')}`],
   [t('pDayLen'),(rh>48?`${nf(rh/24,1)} ${t('days')}`:`${Math.floor(rh)} h ${Math.round(rh%1*60)} min`)+(p.rot<0?' ↺':'')],[t('pGrav'),nf(p.g,2)+' m/s²'],[t('pLight'),`${nf(r*AU/CKMS/60,1)} ${t('cMin')}`],...(MCOUNT[k]!=null?[[t('pMoons'),MCOUNT[k]?`${MCOUNT[k]} · ${t('pMoonsShown')}: ${MOONS.filter(m=>m.p===k).length+(k==='earth'?1:0)}${['jupiter','saturn'].includes(k)?' · '+t('pMoonsNote'):''}`:'0']]:[])]}
 else{const m=MOONS.find(x=>x.k===k);if(!m){el.innerHTML='';return}title=pick(m.n);fact=I18N.en['mf_'+k]?t('mf_'+k):'';
  rows=[[t('pMoonOf'),t(m.p)],[t('pDiam'),nf(2*m.r)+' km'],[t('pDistPl'),nf(m.a)+' km'],[t('pPeriod'),`${nf(Math.abs(m.P),2)} ${t('days')}${m.P<0?' ↺':''}`]]}
 el.innerHTML=`<h4>${esc(title)}</h4><table class="kv">${rows.map(r=>row(r[0],r[1])).join('')}</table>${fact?`<p>${esc(fact)}</p>`:''}${(PA[k]||k==='earth')&&k!=='sun'?`<p class="note" style="color:var(--sun)!important">${esc(t('standHint'))}</p>`:''}`;
}
function venusRow(ms){const va=altOf('venus',ms,S.lat,S.lon),qv=raDecOf('venus',ms),s=sunEcl(ms),qs=toEq(s.lam,0,s.eps),el=Math.acos(clamp(Math.sin(qv.dec*D2R)*Math.sin(qs.dec*D2R)+Math.cos(qv.dec*D2R)*Math.cos(qs.dec*D2R)*Math.cos((qv.ra-qs.ra)*D2R),-1,1))*R2D,sa=sunAlt(ms,S.lat,S.lon).alt;
 return`<div class="r"><span>${esc(t('venus'))}</span><span>${esc(t('alt'))} ${nf(va.alt,1)}° · ${nf(el,1)}° ${esc(t('fromSun'))}</span></div>`+(sa>0&&va.alt>5&&el>15?`<div class="r" style="color:var(--ok)"><span>${esc(t('venusDay'))}</span><span></span></div>`:'')}
function uiTick(force){const now=performance.now();if(!force&&now-lastUi<250)return;lastUi=now;const ms=S.ms,s=ST.s||sunEcl(ms),m=ST.m||moonEcl(ms);
 $('#clock').innerHTML=`<b>${esc(fdate(ms,{dateStyle:'medium',timeStyle:'medium'}))}</b> · ${esc(fdate(ms,{timeStyle:'medium',timeZone:'UTC'}))} UTC`;setDtInput();
 const E=n360(m.lam-s.lam),phase=Math.floor(((E+22.5)%360)/45),cosE=Math.cos(m.bet*D2R)*Math.cos((m.lam-s.lam)*D2R),ill=(1-cosE)/2;
 if(S.tab==='moon'||force){drawPhase(E,S.lat<0&&S.view==='observer');drawDiag(E);$('#phName').textContent=t('ph'+phase);
  $('#phInfo').innerHTML=`${esc(t('illum'))}: <b>${nf(ill*100)}%</b><br>${esc(t('age'))}: ${nf(E/360*29.53,1)} ${esc(t('days'))}<br>${esc(t('elong'))}: ${nf(E)}°`;
  if(!dragD&&document.activeElement!==mEl)mEl.value=Math.round(S.manual?S.elong:E);
  const sd=s.R*AU,md=m.km,q=toEq(s.lam,0,s.eps),qm=toEq(m.lam,m.bet,s.eps),g=gmst(ms);
  $('#cmpT').innerHTML=row(t('cSunDist'),`${nf(sd/1e6,2)} mln km (${nf(s.R,4)} AU)`)+row(t('cMoonDist'),`${nf(md)} km`)+row(t('cLight'),`${nf(sd/CKMS/60,2)} ${t('cMin')}`)+
   row(t('cSunAng'),`${nf(2*Math.atan(695700/sd)*R2D*60,1)}′ / ${nf(2*Math.atan(1737.4/md)*R2D*60,1)}′`)+row(t('cDecl'),`${nf(q.dec,2)}°`)+row(t('cSubSun'),llTxt(q.dec,n180(q.ra-g)))+row(t('cSubMoon'),llTxt(qm.dec,n180(qm.ra-g)));
  const pk=Math.floor(ms/36e5)+L;if(pk!==phCache){phCache=pk;$('#nextPh').innerHTML=nextPhases(ms).map(p=>`<li><span>${esc(t('ph'+p.k/45))}</span><span>${esc(fdate(p.ms,{dateStyle:'medium',timeStyle:'short'}))}</span></li>`).join('')}}
 if(S.tab==='seasons'||force){$('#latOut').textContent=`${nf(S.seaLat,1)}°`;const dec=declAt(ms),di=dayInfo(S.seaLat,dec),noon=90-Math.abs(S.seaLat-dec);
  $('#seaT').innerHTML=row(t('sDate'),fdate(ms,{dateStyle:'long'}))+row(t('cDecl'),`${nf(dec,2)}°`)+row(t('sNoon'),noon>0?`${nf(noon,1)}°`:'—')+
   row(t('sDay'),di.pd?t('polarDayW'):di.pn?t('polarNightW'):`${fHM(di.len)} h`)+row(t('sRise'),di.pd||di.pn?'—':`${fHM(12-di.len/2)} / ${fHM(12+di.len/2)}`)+row(t('seaDist'),`${nf(s.R*AU/1e6,2)} mln km`);drawDayChart()}
 planetCard(ms);if(S.tab==='space'||force){distUpd(ms);fillPrecise()}
 if(S.tab==='sky'||force){renderNight();drawAlt();renderDSO();renderEph()}
 refreshSightLabels();if(S.view==='planet')renderPHud();
 if(S.view==='observer'||S.view==='earth'){const sa=sunAlt(ms,S.lat,S.lon),qm=toEq(m.lam,m.bet,s.eps),ma=altAz(qm.ra,qm.dec,S.lat,S.lon,ms),par=Math.asin(RE/m.km)*R2D,mAlt=ma.alt-par*Math.cos(ma.alt*D2R);
  const rk=S.lat+','+S.lon+','+Math.floor(ms/6e5);if(rk!==riseCache){riseCache=rk;RS=riseSet(ms,S.lat,S.lon)}
  const lst=n360(gmst(ms)+S.lon),solar=(ms/36e5+S.lon/15)%24;const hr=S.h*RE;
  $('#cInfo').innerHTML=`<b>${esc(placeName())}</b> <span style="color:var(--mut)">${esc(llTxt(S.lat,S.lon))}</span>`+
   `<div class="r"><span>${esc(t('obsSun'))}</span><span>${esc(t('alt'))} ${nf(sa.alt,1)}° · ${esc(t('az'))} ${nf(sa.az)}°</span></div>`+
   `<div class="r"><span>${esc(t('obsMoon'))}</span><span>${esc(t('alt'))} ${nf(mAlt,1)}° · ${esc(t('az'))} ${nf(ma.az)}°</span></div>`+
   `<div class="r"><span>${esc(t('rise'))} / ${esc(t('set'))}</span><span>${RS.rise?esc(fT(RS.rise)):'—'} / ${RS.set?esc(fT(RS.set)):'—'}</span></div>`+
   `<div class="r"><span>${esc(t('solarTime'))}</span><span>${fHM(solar)}</span></div>`+venusRow(ms)+
   (S.view==='observer'?`<div class="r"><span>${esc(t('height'))}</span><span>${nf(hr,hr<10?2:0)} km</span></div><div class="r"><span>${esc(t('horizon'))}</span><span>${nf(Math.sqrt(2*RE*hr+hr*hr))} km</span></div>`:'');
  ST.sunAltObs=sa.alt}}

// ================= presentations =================
let CAP=null;
const VLANG={pl:'pl-PL',en:'en-GB',de:'de-DE',es:'es-ES',fr:'fr-FR',uk:'uk-UA'};
const capTxt=st=>[typeof st.t==='function'?st.t():t(st.t),typeof st.x==='function'?st.x():t(st.x)];
const stepDur=st=>st.d||clamp(capTxt(st)[1].split(/\s+/).length*.42+5,9,24);
let VOICES=[],spQ=[],spKeep=0,spWarned=false;const loadVoices=()=>{try{VOICES=window.speechSynthesis?speechSynthesis.getVoices()||[]:[]}catch(e){VOICES=[]}};
try{if(window.speechSynthesis){loadVoices();speechSynthesis.addEventListener?speechSynthesis.addEventListener('voiceschanged',loadVoices):speechSynthesis.onvoiceschanged=loadVoices}}catch(e){}
const isAndroid=/Android/i.test(navigator.userAgent);
function pickVoice(){if(!VOICES.length)loadVoices();const lc=v=>(v.lang||'').toLowerCase().replace('_','-');const m=VOICES.filter(v=>lc(v).startsWith(L));return m.find(v=>v.localService)||m[0]||null}
function voiceUnlock(){try{const ss=window.speechSynthesis;if(!ss)return;const u=new SpeechSynthesisUtterance(' ');u.volume=0;ss.speak(u)}catch(e){}}
function speak(txt){const ss=window.speechSynthesis;spQ=[];clearInterval(spKeep);if(CAP)CAP.speaking=false;if(!ss){if(S.voice&&txt&&!spWarned){spWarned=true;toast(t('noVoice'))}return}try{ss.cancel()}catch(e){}if(!S.voice||!txt)return;
 const v=pickVoice();if(!v&&!spWarned){spWarned=true;toast(VOICES.length?t('noLangVoice'):t('noVoice'))}
 const parts=(txt.match(/[^.!?…;]+[.!?…;]*\s*/g)||[txt]),chunks=[];let cur='';for(const p of parts){if((cur+p).length>200&&cur){chunks.push(cur);cur=p}else cur+=p}if(cur.trim())chunks.push(cur);
 if(CAP)CAP.speaking=true;const myCap=CAP;
 setTimeout(()=>{if(!S.voice)return;chunks.forEach((c,i)=>{const u=new SpeechSynthesisUtterance(c.trim());if(v){u.voice=v;u.lang=v.lang}else u.lang=VLANG[L];u.rate=1;u.pitch=1;u.volume=1;
  u.onend=u.onerror=()=>{if(i===chunks.length-1&&CAP===myCap&&CAP)CAP.speaking=false};spQ.push(u);try{ss.speak(u)}catch(e){}});
  if(!isAndroid)spKeep=setInterval(()=>{try{if(!ss.speaking){clearInterval(spKeep);return}ss.pause();ss.resume()}catch(e){}},9000)},120)}
function present(steps){if(!CAP){FXSNAP={...S.fx};SKSNAP=S.sk}CAP={steps,i:0,auto:true,el:0};$('#vinfo').hidden=true;document.body.classList.add('pres');renderPresSteps();runStep()}
function renderPresSteps(){const el=$('#presSteps');if(!CAP){el.innerHTML='';return}el.innerHTML=CAP.steps.map((st,i)=>{const c=capTxt(st);return`<button data-step="${i}" aria-current="${i===CAP.i}"><b>${i+1}</b><span>${esc(c[0])}<small>${esc(c[1].slice(0,90))}…</small></span></button>`}).join('');const cur=el.querySelector('[aria-current=true]');if(cur)cur.scrollIntoView({block:'nearest'})}
document.addEventListener('click',e=>{const b=e.target.closest('#presSteps [data-step]');if(b&&CAP){CAP.i=+b.dataset.step;runStep()}});
function runStep(){const st=CAP.steps[CAP.i];ANIMS=[];route.visible=false;CAP.el=0;CAP.end=false;S.track=null;S.ptrack=null;S.bFocus='earth';if(st.run)st.run();if(S.playing&&!st.fast){S.sk=SK.hour;updTime()}showCap();renderPresSteps();const c=capTxt(st);speak(c[0]+'. '+c[1])}
function showCap(){const st=CAP.steps[CAP.i],c=capTxt(st);$('#caption').hidden=false;$('#capT').textContent=c[0];$('#capX').textContent=c[1];
 $('#capStep').textContent=CAP.end?t('tourEnd'):CAP.steps.length>1?`${CAP.i+1} / ${CAP.steps.length}`:'';$('#capPrev').disabled=CAP.i===0;$('#capNext').disabled=CAP.i>=CAP.steps.length-1;
 const pa=$('#capAuto');pa.textContent=CAP.auto?'❚❚':'▶';pa.setAttribute('aria-label',t(CAP.auto?'pause':'play'));const vb=$('#capVoice');vb.textContent=t('voice');vb.setAttribute('aria-pressed',!!S.voice)}
function tickCap(dt){if(!CAP)return;const st=CAP.steps[CAP.i];if(st.tick)st.tick(dt);const d=stepDur(st);
 if(CAP.auto&&!CAP.end){CAP.el+=dt;if(CAP.el>=d&&(!CAP.speaking||CAP.el>d*3)){if(CAP.i<CAP.steps.length-1){CAP.i++;runStep()}else{CAP.end=true;CAP.auto=false;showCap()}}}
 $('#capBar').style.width=(CAP.end?100:Math.min(100,CAP.el/d*100)).toFixed(1)+'%'}
$('#capPrev').onclick=()=>{if(CAP&&CAP.i>0){CAP.i--;runStep()}};$('#capNext').onclick=()=>{if(CAP&&CAP.i<CAP.steps.length-1){CAP.i++;runStep()}};
$('#capAuto').onclick=()=>{if(!CAP)return;if(CAP.end){CAP.i=0;CAP.auto=true;runStep();return}CAP.auto=!CAP.auto;showCap()};
$('#capVoice').onclick=()=>{S.voice=!S.voice;if(S.voice){voiceUnlock();spWarned=false}try{localStorage.setItem('globus.voice',S.voice?'1':'')}catch(e){}$('#voiceChk').checked=S.voice;if(CAP){showCap();const c=capTxt(CAP.steps[CAP.i]);speak(c[0]+'. '+c[1])}};
$('#voiceChk').onchange=e=>{S.voice=e.target.checked;if(S.voice){voiceUnlock();spWarned=false;speak(t('voiceTest'))}try{localStorage.setItem('globus.voice',S.voice?'1':'')}catch(er){}if(!S.voice)speak('')};
let FXSNAP=null,SKSNAP=null;$('#capClose').onclick=closeCap;function closeCap(){speak('');CAP=null;if(FXSNAP&&$('#fxRestore').checked){const rs=S.fx.realScale!==FXSNAP.realScale||S.fx.geo!==FXSNAP.geo;Object.assign(S.fx,FXSNAP);if(rs)layoutKey='';if(SKSNAP!=null){S.sk=SKSNAP;updTime()}syncFx();renderChips()}FXSNAP=null;$('#caption').hidden=true;route.visible=false;document.body.classList.remove('pres');renderPresSteps()}
function at(ms,sk,play){S.ms=ms;if(sk!=null)S.sk=sk;S.playing=!!play;updTime();updB(S.ms);EB.tilt.updateMatrixWorld(true)}
const SK={min:12,tenmin:13,hour:14,day:16,week:17};
function perp(v){const p=V().crossVectors(v,V().set(0,1,0));if(p.lengthSq()<1e-6)p.set(1,0,0);return p.normalize()}
function nightAt(lat,lon,from,maxAlt=-15){for(let i=0;i<300;i++){const tm=from+i*36e5/2;if(sunAlt(tm,lat,lon).alt<maxAlt&&sunAlt(tm+36e5,lat,lon).alt<maxAlt)return tm+36e5/2}return from}
function setObs(id,az,alt,h){setPlace(id);S.az=az;S.alt=alt;S.h=h||.0004}
const later=f=>setTimeout(f,90);
function setV(v){S.v0=v;$('#v0').value=v;$('#vOut').textContent=nf(v,2)+' km/s'}
const PS={
 lunar:()=>[
  {fast:1,t:'pr_lunar_t',x:'pr_lunar_x',run:()=>{S.fx.realMoon=1;S.fx.cones=1;syncFx();goView('earth',true);at(ECL[7][1],SK.min,true);const m=moonReal.clone(),p=perp(m);camTo(camB,ctlB,m.clone().multiplyScalar(.5).addScaledVector(p,52).add(V().set(0,14,0)),m.clone().multiplyScalar(.55),2.2)}},
  {fast:1,t:'pr_lunar_t',x:'cap_lunar2',run:()=>{goView('earth',true);at(ECL[7][1]-36e5*1.2,SK.min,true);const m=moonReal.clone();camTo(camB,ctlB,m.clone().multiplyScalar(.93).add(V().set(0,.6,0)),m,2.2)}}],
 sunset:()=>[{fast:1,t:'pr_sunset_t',x:'pr_sunset_x',d:24,run:()=>{goView('observer',true);setPlace('waw');let tm=Date.now();const rs=riseSet(tm,S.lat,S.lon);tm=(rs.set||tm)-25*6e4;at(tm,12,true);const sa=sunAlt(tm,S.lat,S.lon);S.az=sa.az;S.alt=2;S.h=.0003;camO.fov=22;camO.updateProjectionMatrix()}}],
 stars:()=>[
  {t:'pr_stars_t',x:'pr_stars_x',run:()=>{S.fx.stars=1;syncFx();goView('observer',true);setObs('waw',0,40);at(nightAt(S.lat,S.lon,S.ms),SK.min,true);camO.fov=75;camO.updateProjectionMatrix()}},
  {t:'pr_stars_t',x:'cap_stars2',run:()=>{goView('observer',true);setObs('syd',180,42);at(nightAt(S.lat,S.lon,S.ms),SK.min,true);camO.fov=75;camO.updateProjectionMatrix()}}],
 zones:()=>[{t:'pr_zones_t',x:'pr_zones_x',run:()=>{S.fx.cities=1;syncFx();goView('earth',true);at(S.ms,SK.hour,true);const p=perp(sunDirB);camTo(camB,ctlB,p.multiplyScalar(3.6).add(V().set(0,1.6,0)),V(),2)}}],
 polar:()=>[
  {t:'pr_polar_t',x:'pr_polar_x',run:()=>{goView('earth',true);const y=new Date(S.ms).getUTCFullYear();at(Date.UTC(y,11,21,0),SK.hour,true);const sp=V().set(0,-Math.cos(23.44*D2R),Math.sin(23.44*D2R));camTo(camB,ctlB,sp.multiplyScalar(3.4).addScaledVector(sunDirB,1.2),V(),2)}},
  {t:'pr_polar_t',x:'cap_polar2',run:()=>{goView('earth',true);const y=new Date(S.ms).getUTCFullYear();at(Date.UTC(y,5,21,0),SK.hour,true);const np=V().set(0,Math.cos(23.44*D2R),-Math.sin(23.44*D2R));camTo(camB,ctlB,np.multiplyScalar(3.4).addScaledVector(sunDirB,1.2),V(),2)}}],
 curve:()=>[{t:'pr_curve_t',x:'pr_curve_x',d:19,run:()=>{goView('observer',true);setObs('waw',90,0,.0003);const sa=sunAlt(S.ms,S.lat,S.lon);if(sa.alt<5){const rs=riseSet(S.ms,S.lat,S.lon);at((rs.rise||S.ms)+4*36e5,SK.min,false)}camO.fov=70;camO.updateProjectionMatrix();
  const h0=Math.log(.0003),h1=Math.log(6.2);anim(16,e=>{S.h=Math.exp(h0+(h1-h0)*e);S.alt=Math.max(-86,-Math.acos(1/(1+S.h))*R2D-(S.h>1?8*e:2))})}}],
 flight:()=>[{t:'pr_flight_t',x:()=>proofText('flight'),run:()=>{goView('earth',true);at(S.ms,SK.tenmin,false);const a=city('syd'),b=city('scl'),va=ll2v(a.lat,a.lon,1,V()),vb=ll2v(b.lat,b.lon,1,V()),pts=[];
  const om=va.angleTo(vb);for(let i=0;i<=128;i++){const f=i/128,s1=Math.sin((1-f)*om)/Math.sin(om),s2=Math.sin(f*om)/Math.sin(om);pts.push(va.clone().multiplyScalar(s1).addScaledVector(vb,s2).multiplyScalar(1.004+.02*Math.sin(f*Math.PI)))}
  route.geometry.dispose();route.geometry=new THREE.BufferGeometry().setFromPoints(pts);route.visible=true;
  const mid=pts[64].clone();EB.spin.localToWorld(mid);camTo(camB,ctlB,mid.normalize().multiplyScalar(3.3),V(),2)}}],
 gps:()=>[{t:'pr_gps_t',x:'pr_gps_x',run:()=>{S.fx.sats=1;syncFx();goView('earth',true);at(S.ms,SK.tenmin,true);camTo(camB,ctlB,V().set(9,5,13),V(),2)}}],
 planets:()=>[{t:'pr_planets_t',x:'pr_planets_x',run:()=>{if(S.fx.realScale){S.fx.realScale=0;syncFx();layoutKey=''}goView('system',true);S.sk=SK.hour;S.playing=true;updTime();later(()=>focusA('jupiter'))}},{t:'pr_planets_t',x:'pf_saturn',run:()=>{goView('system',true);later(()=>focusA('saturn'))}}],
 gravity:()=>[{t:'pr_gravity_t',x:'pr_gravity_x',run:()=>{S.fx.grav=1;syncFx();goView('earth',true);camTo(camB,ctlB,V().set(0,1.5,5.5),V(),2)}}],
 phases:()=>[{fast:1,t:'pr_phases_t',x:'pr_phases_x',d:16,run:()=>{openTab('moon');S.manual=false;mMan.checked=false;goView('earth',true);S.fx.realMoon=1;syncFx();at(S.ms,SK.day-1,true);camTo(camB,ctlB,V().set(0,150,.01),V(),2.2)}}]
};
function eclSteps(i){const e=typeof i==='number'?ECL[i]:i,prep=()=>{S.manual=false;mMan.checked=false;S.incl=true;$('#mIncl').checked=true;S.fx.realMoon=1;S.fx.cones=1;syncFx()};
 if(e[0]==='s')return[{fast:1,t:()=>t('solarEcl')+' · '+fdate(e[1],{dateStyle:'long',timeZone:'UTC'}),x:i===2?'pr_solar_x':'cap_solar',d:16,run:()=>{prep();goView('earth',true);at(e[1]-20*6e4,SK.min,true);camTo(camB,ctlB,sunDirB.clone().multiplyScalar(3.1).add(V().set(0,.5,0)),V(),2.2)}},
  {fast:1,t:()=>t('solarEcl'),x:'cap_solar2',run:()=>{prep();goView('earth',true);at(e[1]-3*36e5,SK.min,true);const p=perp(sunDirB);camTo(camB,ctlB,p.multiplyScalar(40).addScaledVector(sunDirB,20).add(V().set(0,10,0)),moonReal.clone().multiplyScalar(.5),2.2)}}];
 return[{fast:1,t:()=>t('lunarEcl')+' · '+fdate(e[1],{dateStyle:'long',timeZone:'UTC'}),x:'pr_lunar_x',d:16,run:()=>{prep();goView('earth',true);at(e[1]-90*6e4,SK.min,true);const m=MB.grp.position.clone();camTo(camB,ctlB,m.clone().multiplyScalar(.9).add(V().set(0,.8,0)),m,2.2);S.bFocus='moon';renderChips()}}]}
const PR={...Object.fromEntries(Object.keys(PS).map(k=>[k,()=>present(PS[k]())])),ships:()=>openDemo('ships'),erat:()=>openDemo('erat'),solar:()=>present(eclSteps(2))};
function runProof(id){closeDemo();$('#panel').classList.remove('open');if(PR[id])PR[id]()}
function showEclipse(i){closeDemo();$('#panel').classList.remove('open');present(eclSteps(i))}
function seaCam(ms){S.ms=ms;updTime();updA(ms);const e=PA.earth.pos.clone();camTo(camA,ctlA,e.clone().multiplyScalar(.7).addScaledVector(perp(e),18).add(V().set(0,8,0)),e,2)}
const TOURS={
 sys:()=>[{t:'tour_sys_t',x:'tour_sys_intro',run:()=>{if(S.fx.realScale){S.fx.realScale=0;syncFx()}layoutKey='';goView('system',true);S.focus=null;S.sk=17;S.playing=true;updTime()}},
  {t:'sun',x:'pf_sun',run:()=>{goView('system',true);later(()=>focusA('sun'))}},
  ...PL.filter(p=>!p.dwarf).map(p=>({t:p.k,x:'pf_'+p.k,run:()=>{if(S.fx.realScale){S.fx.realScale=0;syncFx();layoutKey=''}goView('system',true);later(()=>focusA(p.k))}})),
  {t:'fx_realScale',x:'tour_scale',d:18,run:()=>{S.fx.realScale=1;syncFx();layoutKey='';goView('system',true)}}],
 sea:()=>[{t:'dayNight',x:'dayNightTxt',run:()=>{goView('earth',true);at(S.ms,SK.hour,true);const p=perp(sunDirB);camTo(camB,ctlB,p.multiplyScalar(3.6).add(V().set(0,1.6,0)),V(),2)}},
  {fast:1,t:'seaTitle',x:'seaTxt1',d:22,run:()=>{openTab('seasons');goView('seasons',true);S.sk=17;S.playing=true;updTime();camTo(camA,ctlA,V().set(20,70,125),V(),2)}},
  {t:'solJun',x:'t_sea_jun',run:()=>{goView('seasons',true);S.playing=false;S.seaLat=52.2;seaCam(ghostDates()[1])}},
  {t:'solDec',x:'t_sea_dec',run:()=>{goView('seasons',true);S.playing=false;seaCam(ghostDates()[3])}},
  {t:'seaTitle',x:'seaTxt2',run:()=>{goView('seasons',true);S.playing=false;seaCam(Date.UTC(new Date(S.ms).getUTCFullYear(),0,4,12))}},
  ...PS.polar()],
 moon:()=>[...PS.phases(),
  {fast:1,t:'t_lock_t',x:'t_moon_lock',d:18,run:()=>{goView('earth',true);S.fx.realMoon=1;syncFx();at(S.ms,15,true)},tick:()=>{const m=MB.grp.position,L0=m.length();camB.position.copy(m).multiplyScalar(1-2.2/L0).add(_up.set(0,.5,0));ctlB.target.copy(m)}},
  {t:'t_rise_t',x:'t_earthrise',d:18,run:()=>{goView('earth',true);at(S.ms,14,true)},tick:()=>{const m=MB.grp.position;camB.position.copy(m).addScaledVector(tmp2.copy(m).normalize(),.6).add(_up.set(0,.35,0));ctlB.target.set(0,0,0)}},
  ...eclSteps(2),...PS.lunar(),
  {fast:1,t:'inclMoon',x:'inclNote',d:20,run:()=>{S.manual=false;mMan.checked=false;S.fx.orbits=1;syncFx();goView('earth',true);at(S.ms,16,true);camTo(camB,ctlB,V().set(0,25,110),V(),2.2)}}],
 round:()=>['lunar','sunset','stars','zones','polar','curve','flight','gps','planets','gravity'].flatMap(k=>PS[k]()),
 geo:()=>[{fast:1,t:'tour_geo_t',x:'t_geo1',run:()=>{S.fx.geo=0;S.fx.realScale=0;syncFx();layoutKey='';goView('system',true);S.sk=17;S.playing=true;updTime()}},
  {fast:1,t:'fx_geo',x:'retroTxt',d:26,run:()=>{S.fx.geo=1;syncFx();layoutKey='';goView('system',true);S.sk=17;S.playing=true;updTime();camTo(camA,ctlA,V().set(0,190,170),V(),2)}},
  {fast:1,t:'mars',x:'t_geo3',d:22,run:()=>{S.fx.geo=1;syncFx();goView('system',true);S.focus=null;S.sk=17;S.playing=true;updTime();camTo(camA,ctlA,V().set(0,105,45),V(),2)}}],
 grav:()=>[{t:'gravTitle',x:'gravTxt',run:()=>{S.fx.grav=1;syncFx();goView('earth',true);camTo(camB,ctlB,V().set(0,1.5,5.5),V(),2)}},
  {t:'cannonTitle',x:'t_can_slow',d:14,run:()=>{S.fx.grav=0;syncFx();setV(4);fire()}},
  {t:'cannonTitle',x:'t_can_orbit',d:25,run:()=>{setV(7.85);fire()}},
  {t:'cannonTitle',x:'t_can_esc',d:18,run:()=>{setV(11.2);fire()}},
  {t:'satTitle',x:'satTxt',run:()=>{S.fx.sats=1;syncFx();goView('earth',true);at(S.ms,13,true);camTo(camB,ctlB,V().set(9,5,13),V(),2)}},
  {t:'satGeo',x:'t_geo',d:16,run:()=>{S.fx.sats=1;syncFx();goView('earth',true);at(S.ms,14,true);camTo(camB,ctlB,V().set(0,22,26),V(),2)}}]
};
const TOURK=['sys','geo','sea','moon','round','grav'];
function renderTours(){$('#tourList').innerHTML=TOURK.map(k=>`<div class="card tour"><h3>${esc(t('tour_'+k+'_t'))}</h3><p>${esc(t('tour_'+k+'_d'))}</p><button class="act" data-tour="${k}">▶ ${esc(t('start'))}</button></div>`).join('')}
document.addEventListener('click',e=>{const b=e.target.closest('[data-tour]');if(b){closeDemo();$('#panel').classList.remove('open');present(TOURS[b.dataset.tour]())}});
// ================= 2D demos =================
const md=$('#modal'),mc=$('#mCanvas'),mx=mc.getContext('2d');let DEMO=null;
function closeDemo(){md.hidden=true;DEMO=null}
$('#mClose').onclick=closeDemo;md.addEventListener('click',e=>{if(e.target===md)closeDemo()});
document.addEventListener('keydown',e=>{if(e.key==='Escape'){if(!md.hidden)closeDemo();else if(CAP)closeCap()}});
function openDemo(k){md.hidden=false;DEMO={k,d:2,eye:2,flat:false,play:true,t0:performance.now()};const c=$('#mCtrl');
 if(k==='ships'){$('#mTitle').textContent=t('pr_ships_t');$('#mText').textContent=t('shipTxt');
  c.innerHTML=`<label class="rng"><span>${esc(t('shipDist'))}</span> <output id="dO"></output><input type="range" id="dR" min="2" max="40" step=".1" value="2"></label><label class="rng"><span>${esc(t('eyeH'))}</span> <output id="eO"></output><input type="range" id="eR" min="1" max="60" step="1" value="2"></label><label class="row"><input type="checkbox" id="fR"><span>${esc(t('flatMode'))}</span></label><label class="row"><input type="checkbox" id="pR" checked><span>${esc(t('animate'))}</span></label>`;
  $('#dR').oninput=e=>{DEMO.d=+e.target.value;DEMO.play=false;$('#pR').checked=false};$('#eR').oninput=e=>DEMO.eye=+e.target.value;$('#fR').onchange=e=>DEMO.flat=e.target.checked;$('#pR').onchange=e=>{DEMO.play=e.target.checked}}
 else{$('#mTitle').textContent=t('pr_erat_t');$('#mText').textContent=t('eratTxt');c.innerHTML=`<label class="row"><input type="checkbox" id="fR"><span>${esc(t('flatMode'))}</span></label>`;$('#fR').onchange=e=>{DEMO.flat=e.target.checked;$('#mText').textContent=t(DEMO.flat?'eratFlat':'eratTxt')}}
 requestAnimationFrame(demoFrame)}
function demoFrame(now){if(!DEMO)return;const w=mc.clientWidth,h=mc.clientHeight,pr=Math.min(devicePixelRatio||1,2);if(mc.width!==Math.round(w*pr)){mc.width=Math.round(w*pr);mc.height=Math.round(h*pr)}mx.setTransform(pr,0,0,pr,0,0);
 if(DEMO.k==='ships')drawShip(w,h,now);else drawErat(w,h);requestAnimationFrame(demoFrame)}
function drawShip(w,h,now){const D=DEMO;if(D.play){D.d=2+((now-D.t0)/1000*2.2)%38;const r=$('#dR');if(r)r.value=D.d}
 const x=mx,hy=h*.55;let g=x.createLinearGradient(0,0,0,hy);g.addColorStop(0,'#3d78c2');g.addColorStop(1,'#b9d6ee');x.fillStyle=g;x.fillRect(0,0,w,hy);g=x.createLinearGradient(0,hy,0,h);g.addColorStop(0,'#2f6d93');g.addColorStop(1,'#0f3550');x.fillStyle=g;x.fillRect(0,hy,w,h-hy);
 const Rm=RE*1000,dm=D.d*1000,dh=Math.sqrt(2*Rm*D.eye),hidden=D.flat?0:Math.max(0,(dm-dh))**2/(2*Rm),H=40;
 const pxPerRad=w*14,s=pxPerRad/dm,shH=H*s,shW=90*s,cx=w*.5;const base=hy+hidden*s;
 x.save();x.beginPath();x.rect(0,0,w,hy+(D.flat?shH:0)+.5);x.clip();
 x.fillStyle='#1d232c';x.beginPath();x.moveTo(cx-shW/2,base-shH*.28);x.lineTo(cx+shW/2,base-shH*.28);x.lineTo(cx+shW*.42,base);x.lineTo(cx-shW*.42,base);x.closePath();x.fill();
 x.fillStyle='#e8ecf1';x.fillRect(cx-shW*.25,base-shH*.55,shW*.4,shH*.27);x.fillStyle='#c0392b';x.fillRect(cx+shW*.05,base-shH*.72,shW*.08,shH*.17);
 x.strokeStyle='#1d232c';x.lineWidth=Math.max(1,shW*.015);x.beginPath();x.moveTo(cx-shW*.05,base-shH*.55);x.lineTo(cx-shW*.05,base-shH);x.stroke();x.restore();
 x.strokeStyle='rgba(255,255,255,.35)';x.beginPath();x.moveTo(0,hy);x.lineTo(w,hy);x.stroke();
 const iw=Math.min(220,w*.32),ih=iw*.5,ix=w-iw-10,iy=10;x.fillStyle='rgba(0,0,0,.55)';x.fillRect(ix,iy,iw,ih);x.strokeStyle='#9fc4ff';x.lineWidth=1.5;x.beginPath();
 if(D.flat){x.moveTo(ix+8,iy+ih*.7);x.lineTo(ix+iw-8,iy+ih*.7)}else x.arc(ix+iw/2,iy+ih*.7+iw*1.4,iw*1.4,-Math.PI/2-.33,-Math.PI/2+.33);x.stroke();
 const fr=(D.d-2)/38,sx=ix+16+fr*(iw-32),sy=D.flat?iy+ih*.7:iy+ih*.7+iw*1.4-Math.sqrt((iw*1.4)**2-(sx-ix-iw/2)**2);x.fillStyle='#ffb547';x.fillRect(sx-3,sy-8,6,8);x.fillStyle='#fff';x.fillRect(ix+14,iy+ih*.7-10-(D.flat?0:6),3,10);
 x.strokeStyle='rgba(255,181,71,.6)';x.setLineDash([3,3]);x.beginPath();x.moveTo(ix+15,iy+ih*.7-10-(D.flat?0:6));x.lineTo(sx,sy-8);x.stroke();x.setLineDash([]);
 $('#mOut').textContent=`${t('shipDist')}: ${nf(D.d,1)} km · ${t('horizonAt')}: ${nf(dh/1000,1)} km · ${t('hidden')}: ${nf(Math.min(hidden,H),1)} m / ${H} m`;
 const dO=$('#dO'),eO=$('#eO');if(dO)dO.textContent=nf(D.d,1)+' km';if(eO)eO.textContent=D.eye+' m'}
function drawErat(w,h){const x=mx,D=DEMO;x.fillStyle='#071020';x.fillRect(0,0,w,h);const cx=w/2,cy=h*1.55,R0=h*1.25,a7=7.2*D2R;
 const ray=(x1,y1,x2,y2)=>{x.beginPath();x.moveTo(x1,y1);x.lineTo(x2,y2);x.stroke()};
 if(!D.flat){x.fillStyle='#164a7a';x.beginPath();x.arc(cx,cy,R0,0,TAU);x.fill();x.fillStyle='#3a6b34';x.beginPath();x.arc(cx,cy,R0,-Math.PI/2-.35,-Math.PI/2+.35);x.lineTo(cx,cy);x.fill();
  const A=-Math.PI/2,B=-Math.PI/2-a7,p=(an,r)=>[cx+Math.cos(an)*r,cy+Math.sin(an)*r];x.strokeStyle='rgba(255,207,115,.55)';x.lineWidth=1.2;for(let i=-6;i<=6;i++){const X=cx+i*w*.07;ray(X,0,X,h)}
  const[s1x,s1y]=p(A,R0),[s2x,s2y]=p(B,R0),[t1x,t1y]=p(A,R0+40),[t2x,t2y]=p(B,R0+40);x.strokeStyle='#fff';x.lineWidth=3;ray(s1x,s1y,t1x,t1y);ray(s2x,s2y,t2x,t2y);
  x.strokeStyle='rgba(255,255,255,.5)';x.lineWidth=1;x.setLineDash([4,4]);ray(cx,cy,t1x,t1y);ray(cx,cy,t2x,t2y);x.setLineDash([]);
  x.strokeStyle='#ffb547';x.lineWidth=2;x.beginPath();x.arc(t2x,t2y,26,-Math.PI/2,-Math.PI/2-a7,true);x.stroke();x.fillStyle='rgba(0,0,0,.6)';x.beginPath();x.moveTo(s2x,s2y);x.lineTo(t2x,t2y);x.lineTo(s2x+40*Math.tan(a7)*.9,s2y-2);x.fill();
  x.fillStyle='#fff';x.font='600 13px Inter,sans-serif';x.fillText('Syene',s1x+6,s1y-8);x.fillText('Alexandria',s2x-80,s2y-12);x.fillStyle='#ffb547';x.fillText('7,2°',t2x-48,t2y-26);x.fillText('800 km',(s1x+s2x)/2-20,s1y+18);
  $('#mOut').textContent=`360° / 7,2° = 50 → 50 × 800 km ≈ ${nf(40000)} km`}
 else{x.fillStyle='#3a6b34';x.fillRect(0,h*.82,w,h*.18);const sx=w*.58,sy=h*.1;x.fillStyle='#ffd27a';x.beginPath();x.arc(sx,sy,14,0,TAU);x.fill();x.strokeStyle='rgba(255,207,115,.5)';x.lineWidth=1;for(let i=0;i<12;i++){const X=w*.05+i*w*.08;ray(sx,sy,X,h*.82)}
  const g1=sx,g2=sx-w*.25;x.strokeStyle='#fff';x.lineWidth=3;ray(g1,h*.82,g1,h*.82-30);ray(g2,h*.82,g2,h*.82-30);x.fillStyle='#fff';x.font='600 13px Inter,sans-serif';x.fillText('Syene',g1+6,h*.82+18);x.fillText('Alexandria',g2-30,h*.82+18);
  x.fillStyle='#ffb547';x.fillText('≈ 6 300 km ?',sx+20,sy+5);$('#mOut').textContent=`800 km / tan 7,2° ≈ ${nf(800/Math.tan(a7))} km`}}

// ================= input: picking & observer look =================
const ray=new THREE.Raycaster(),ndc=new THREE.Vector2();let pd=null;
cv.addEventListener('pointerdown',e=>{const pl=S.view==='planet';pd={x:e.clientX,y:e.clientY,az:pl?S.paz:S.az,alt:pl?S.palt:S.alt};if(S.view==='observer'||pl)cv.setPointerCapture(e.pointerId)});
cv.addEventListener('pointermove',e=>{if(!pd)return;if(Math.hypot(e.clientX-pd.x,e.clientY-pd.y)>4){S.track=null;S.ptrack=null}if(S.view==='planet'){const k=camP.fov/cv.clientHeight;S.paz=n360(pd.az-(e.clientX-pd.x)*k);S.palt=clamp(pd.alt+(e.clientY-pd.y)*k,-89,89);return}if(S.view!=='observer')return;const k=camO.fov/cv.clientHeight;S.az=n360(pd.az-(e.clientX-pd.x)*k);S.alt=clamp(pd.alt+(e.clientY-pd.y)*k,-89,89)});
cv.addEventListener('dblclick',e=>{if(S.view!=='earth')return;const b=cv.getBoundingClientRect();ndc.set((e.clientX-b.left)/b.width*2-1,-(e.clientY-b.top)/b.height*2+1);ray.setFromCamera(ndc,camB);if(ray.intersectObject(MB.mesh)[0])focusB('moon');else if(ray.intersectObject(EB.mesh)[0])focusB('earth')});
cv.addEventListener('pointerup',e=>{if(!pd)return;const moved=Math.hypot(e.clientX-pd.x,e.clientY-pd.y);pd=null;if(moved>5)return;const b=cv.getBoundingClientRect();ndc.set((e.clientX-b.left)/b.width*2-1,-(e.clientY-b.top)/b.height*2+1);
 if(S.view==='earth'){ray.setFromCamera(ndc,camB);const hit=ray.intersectObject(EB.mesh)[0];if(hit){if(S.mlOn){const p=EB.spin.worldToLocal(hit.point.clone()).normalize(),la=Math.asin(p.y)*R2D,lo=Math.atan2(-p.z,p.x)*R2D;const near=S.marks.findIndex(k=>{const q=ll2v(k.lat,k.lon,1.03,V());EB.spin.localToWorld(q);q.project(camB);return Math.hypot((q.x-ndc.x)*b.width/2,(q.y-ndc.y)*b.height/2)<22});if(near>=0)S.marks.splice(near,1);else if(S.marks.length<MLMAX)S.marks.push({lat:la,lon:lo});else toast(t('mlMax'));pinUI();return}if(!S.pinOn)return;{const q=ll2v(S.lat,S.lon,1.03,V());EB.spin.localToWorld(q);q.project(camB);if(Math.hypot((q.x-ndc.x)*b.width/2,(q.y-ndc.y)*b.height/2)<26){removeMarker();return}}if(S.place!=='custom')S.prevPlace=S.place;const p=EB.spin.worldToLocal(hit.point.clone()).normalize();S.lat=Math.asin(p.y)*R2D;S.lon=Math.atan2(-p.z,p.x)*R2D;S.place='custom';renderChips();riseCache=''}}
 else if(S.view==='system'){ray.setFromCamera(ndc,camA);const hit=ray.intersectObjects(PL.map(p=>PA[p.k].mesh).concat([sunA,MA.mesh]))[0];if(!hit)return;const key=hit.object===sunA?'sun':hit.object===MA.mesh?'moon':hit.object.userData.key;
  if(key!=='sun'&&S.focus===key&&!S.fx.geo){standOn(key,hit.point);return}if(key==='moon'){S.focus=null;toast(t('moon'));return}focusA(key)}});
cv.addEventListener('wheel',e=>{if(S.view==='planet'){e.preventDefault();camP.fov=clamp(camP.fov*Math.exp(e.deltaY*.001),1,100);camP.updateProjectionMatrix();return}if(S.view!=='observer')return;e.preventDefault();camO.fov=clamp(camO.fov*Math.exp(e.deltaY*.001),4,100);camO.updateProjectionMatrix()},{passive:false});
$$('#look button').forEach(b=>b.onclick=()=>{S.track=null;S.ptrack=null;if(S.view==='planet'){S.paz=+b.dataset.az;S.palt=Math.max(S.palt,5)}else{S.az=+b.dataset.az;S.alt=Math.max(S.alt,5)}});
document.addEventListener('keydown',e=>{if(e.target.matches('input,select,textarea'))return;if(/^Arrow/.test(e.key)){S.track=null;S.ptrack=null}if(e.key===' '){e.preventDefault();S.playing=!S.playing;updTime()}
 if(S.view==='planet'){if(e.key==='ArrowLeft')S.paz=n360(S.paz-5);if(e.key==='ArrowRight')S.paz=n360(S.paz+5);if(e.key==='ArrowUp')S.palt=Math.min(89,S.palt+3);if(e.key==='ArrowDown')S.palt=Math.max(-89,S.palt-3)}
 if(S.view==='observer'){if(e.key==='ArrowLeft')S.az=n360(S.az-5);if(e.key==='ArrowRight')S.az=n360(S.az+5);if(e.key==='ArrowUp')S.alt=Math.min(89,S.alt+3);if(e.key==='ArrowDown')S.alt=Math.max(-89,S.alt-3)}});

// ================= resize & loop =================
let W=1,H=1;function resize(){W=stage.clientWidth;H=stage.clientHeight;R.setSize(W,H,false);for(const c of[camA,camB,camO,camP]){c.aspect=W/H;c.updateProjectionMatrix()}}
new ResizeObserver(resize).observe(stage);resize();
const cDay=new THREE.Color(0x5f9bd8),cNight=new THREE.Color(0x02040a),cTw=new THREE.Color(0xf08a4b),cTmp=new THREE.Color();
let last=performance.now();
function frame(now){const dt=Math.min(.1,(now-last)/1000);last=now;
 if(S.playing){S.ms+=dt*speed()*1000;S.ms=clamp(S.ms,Date.UTC(1700,0,1),Date.UTC(2300,0,1))}
 stepAnims(dt);tickCap(dt);stepCannon(dt);updB(S.ms);
 const fx=S.fx,v=S.view;
 if(v==='planet'){updPlanet(S.ms,dt);trackP();updArcsP();R.setClearColor(0);if(S.fish!=='off')renderFish(SP,camP.position,PFR);else{PROJ=null;R.render(SP,camP)}updLabels(camP,'P',W,H);skyPost(false)}
 else if(v==='system'||v==='seasons'){updA(S.ms);ctlA.update();starsA.grp.position.copy(camA.position);starsA.grp.rotation.x=-23.44*D2R;starsA.grp.visible=!!fx.stars;if(starsA.mat.uniforms.op)starsA.mat.uniforms.op.value=S.starB||1;R.setClearColor(0x000000);R.render(SA,camA);updLabels(camA,'A',W,H)}
 else{const obs=v==='observer';EB.atmo.visible=fx.atmo&&!obs;EB.clouds.visible=fx.clouds&&!obs;EB.grid.visible=!!fx.grid;EB.axis.visible=fx.axis&&!obs;cones.visible=fx.cones&&!obs;rays.visible=fx.rays&&!obs;satG.visible=!!fx.sats;gravG.visible=fx.grav&&!obs;
  moonOrbit.visible=nodeLine.visible=fx.orbits&&!obs;updMarks();pin.visible=!obs&&!!S.pinOn;pin.position.copy(ll2v(S.lat,S.lon,1.02,V()));pin.quaternion.setFromUnitVectors(Y,tmp.copy(pin.position).normalize().negate());
  trail.visible=ball.visible=mtn.visible=CN.n>0&&!obs;
  let cam=camB;skyDome.visible=obs;EB.mat.uniforms.hz.value=obs?1:0;MB.mat.uniforms.sa.value=0;if(obs){updObserver();cam=camO;{const sa0=Math.sin((ST.sunAltObs!=null?ST.sunAltObs:0)*D2R);skyDome.position.copy(camO.position);skyMat.uniforms.up.value.copy(OBS.up);skyMat.uniforms.sun.value.copy(sunDirB);hazeCol(sa0,EB.mat.uniforms.haze.value);MB.mat.uniforms.sa.value=smooth(-.1,.15,sa0)}const a=ST.sunAltObs!=null?ST.sunAltObs:sunAlt(S.ms,S.lat,S.lon).alt;cTmp.copy(cNight).lerp(cDay,smooth(-8,10,a));cTmp.lerp(cTw,Math.exp(-(((a+1)/5)**2))*.45*(1-smooth(0,10,a)));R.setClearColor(cTmp);starsB.mat.uniforms.op.value=(1-smooth(-14,-3,a))*(S.starB||1)}
  else{followB();ctlB.rotateSpeed=clamp((S.bFocus==='moon'?camB.position.distanceTo(ctlB.target)/RMOON-1:camB.position.length()-1)*.45,.04,.6);ctlB.zoomSpeed=1;ctlB.update();R.setClearColor(0x000000);starsB.mat.uniforms.op.value=S.starB||1}
  starsB.mw.mat.uniforms.op.value=starsB.mat.uniforms.op.value*(obs?1:.8);starsB.grp.position.copy(cam.position);starsB.grp.rotation.x=EB.tilt.rotation.x;starsB.grp.visible=!!fx.stars;starsB.lm.opacity=obs?.35:.18;
  SKY.grp.visible=obs&&!!fx.skyPl;if(obs&&(fx.skyPl||fx.sunArc)){updSky(S.ms,cam,smooth(-9,2,ST.sunAltObs!=null?ST.sunAltObs:0));SKY.mat.uniforms.op.value=1}updArcsB();eclLine.visible=equLine.visible=obs&&!!fx.skylines;eclLine.position.copy(cam.position);
  skyPre(obs);if(obs&&S.fish!=='off')renderFish(SB,camO.position,OBS);else{PROJ=null;R.render(SB,cam)}updLabels(cam,'B',W,H);skyPost(obs&&S.fish==='off')}
 uiTick(false);requestAnimationFrame(frame)}

// ================= init =================
function initWorld(){const lo=$('#loading');if(window.__WORLD){try{paintEarth(window.__WORLD);lo.hidden=true}catch(e){lo.textContent=t('mapFail');setTimeout(()=>lo.hidden=true,5000)}}else if(window.__WORLDFAIL){lo.textContent=t('mapFail');setTimeout(()=>lo.hidden=true,6000)}}
if(window.__WORLD||window.__WORLDFAIL)initWorld();else window.addEventListener('worldready',initWorld,{once:true});
setTimeout(()=>{if(!window.__WORLD&&!$('#loading').hidden){$('#loading').textContent=t('mapFail');setTimeout(()=>$('#loading').hidden=true,5000)}},15000);
let tab0='tours';try{tab0=localStorage.getItem('globus.tab')||'moon'}catch(e){}openTab(['tours','space','sky','photo','moon','events','seasons','physics','proofs','fx'].includes(tab0)?tab0:'tours');try{S.voice=localStorage.getItem('globus.voice')==='1';const z=localStorage.getItem('globus.tz');if(['dev','utc','sol'].includes(z))S.tz=z}catch(e){}$('#pZone').value=S.tz;$('#voiceChk').checked=!!S.voice;
seaLat.value=S.seaLat;applyI18n();
const h0=(location.hash||'').slice(1);goView(['system','earth','seasons','observer','planet'].includes(h0)?h0:'earth');
updB(S.ms);EB.tilt.updateMatrixWorld(true);{const p=ll2v(S.lat,S.lon,1,V());EB.spin.localToWorld(p);camB.position.copy(p.normalize().multiplyScalar(3.4).add(V().set(0,.6,0)));ctlB.target.set(0,0,0)}
resetCamA();
requestAnimationFrame(frame);
if(location.protocol==='file:')window.__dbg={eCv,lCv,moonCv,paintEarth,PV,standOn,PA,MA,S,camA,ctlA,camO,gravG,rays,SA,SB,SP,EB,MB};
}

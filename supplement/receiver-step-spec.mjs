import assert from 'node:assert/strict';
export function readerSpec(id,r,w,le,re,ref) {
  const out=(st,dx=0,patch={})=>({st,dx,patch});
  switch(r.op) {
    case 'stop':case 'abort':return out(null);
    case 'jump':return out(r.next);
    case 'home':return le?out(r.target):out(id,-1);
    case 'seekRight':return re?out(r.next):out(id,1);
    case 'launch':return re?out(null):out(r.next,1,{literal:r.bit});
    case 'ready':return out(r.next,0,{binReady:true});
    case 'mark':return out(r.next,0,{cursor:true});
    case 'cursor':
      if(!w.cursor)return re?out(null):out(id,1);
      if(r.action==='next')return re?out(r.targets[1],0,{cursor:false}):out(r.targets[2],1,{cursor:false});
      if(r.action==='read_literal')return out(r.targets[w.literal===null?0:1+w.literal],0,w.literal===null?{cursor:false}:{});
      if(r.action==='read_ref')return out(r.targets[+ref]);
      assert.ok(['publish0','publish1'].includes(r.action));return out(r.targets[0],0,{display:+r.action.slice(-1)});
    case 'ifodd':return out(w.digits[r.a]%2?r.yes:r.no);
    case 'compare': {
      const d=w.digits[r.a]-(r.immediate??(r.b?w.digits[r.b]:0));
      const sign=d===0?r.m:Math.sign(d);
      return re?out(r.targets[1+sign]):out(r.ids[1+sign],1);
    }
    case 'sweep': {
      const x=w.digits[r.dest],y=r.src?w.digits[r.src]:0;
      const integers={inc:x+r.m,dec:x-r.m,add:x+y+r.m,shl:x*2+r.m,
        shr:Math.floor((x+16*r.m)/2),copy:y,clear:0};
      const v=integers[r.action]; assert.ok(Number.isInteger(v));
      const patch={digits:{...w.digits,[r.dest]:(v+16)%16}};
      if(r.action==='shr')return le?out(r.next,0,patch):out(r.ids[x%2],-1,patch);
      const carry=+(v<0||v>=16);return re?out(carry?r.abort:r.next,0,patch):out(r.ids[carry],1,patch);
    }
    case 'flip':case 'zeroTail':case 'constant': {
      if(r.op==='constant' && re && !r.last)return out(r.overflow);
      const v=r.op==='flip'?(w.digits[r.a]^1):r.op==='constant'?r.digit:0;
      const patch={digits:{...w.digits,[r.a]:v}};
      if(r.op==='flip'||re)return out(r.next,0,patch);
      return out(r.op==='constant'?r.more:id,1,patch);
    }
    default:assert.fail('unrecognized row '+r.op);
  }
}

// Keep the official player in a separate tab so the chart stays clear.
window.Nocturne = (() => {
  const entry=document.createElement('button');
  let tr, player;
  function init(api){
    tr=api.tr;
    entry.className='btn';
    entry.id='nocturne';
    entry.innerHTML=`<svg viewBox="0 0 40 40" aria-hidden="true">
      <circle cx="20" cy="20" r="19" fill="#070d17" stroke="#c7a46a"/>
      <g fill="none" stroke="#65727f" stroke-width=".55">
        <circle cx="20" cy="20" r="17"/><circle cx="20" cy="20" r="15"/>
        <circle cx="20" cy="20" r="13"/><circle cx="20" cy="20" r="11"/>
      </g>
      <path fill="#afc7dc" opacity=".28" d="M3 14Q5 9 10 5l5 8-3 4zm34 12q-2 5-7 9l-5-8 3-4z"/>
      <circle cx="20" cy="20" r="8" fill="#bc8d50" stroke="#ecd098"/>
      <path d="M19 14a6 6 0 0 0 5 10 5.5 5.5 0 0 1-5-10" fill="#fff0be"/>
      <circle cx="20" cy="20" r="1.4" fill="#0c1825"/>
    </svg>`;
    document.querySelector('#zoom').insertBefore(entry,document.querySelector('#veil'));
    entry.onclick=open;
    window.addEventListener('message',event=>{
      if(event.origin!==location.origin || event.source!==player || event.data?.type!=='nocturne')return;
      entry.classList.toggle('spinning',event.data.playing===true);
      refresh();
    });
    refresh();
  }
  function refresh(){
    entry.title=tr('夜曲 · 在新标签页打开','Nocturne · Open in a new tab')+' · Fly Me to the Moon · The Macarons Project';
    entry.setAttribute('aria-label',entry.title);
  }
  function open(){
    if(player && !player.closed){player.focus();return;}
    player=window.open('nocturne.html','_blank');
  }
  return {init,open,refresh};
})();

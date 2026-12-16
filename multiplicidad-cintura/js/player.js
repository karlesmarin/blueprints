// Codex basado en GPT-6, versión y esfuerzo no expuestos, hilo Prometeox, 16-12-2026.
// Reproduce la interfaz real en una copia de solo lectura. El navegador no inicia nada hasta el clic.
(function(){
  'use strict';
  function playSimulation(source,language,launch=document.activeElement,mode='case'){
    if(document.getElementById('labMovie'))return;
    const es=language==='es',t=(a,b)=>es?a:b;
    const url=new URL(source,location.href);
    if(url.protocol!==location.protocol||url.host!==location.host)return;
    const scene=/^#(fig|lab)-[1-9]\d*$/.test(url.hash)?url.hash:'';
    url.search='';url.hash=scene;
    url.searchParams.set('lang',es?'es':'en');url.searchParams.set('simulation',mode==='research'?'research':'case');
    const stage=document.createElement('dialog');stage.id='labMovie';
    stage.setAttribute('aria-label',mode==='research'?t('Cómo investigar','Using Research'):t('Simulación de una consulta','Simulated consultation'));
    stage.innerHTML='<div class="movieView"></div><div class="movieFoot"><div class="movieText"><b></b><span role="status"></span></div><div class="movieActions"><button id="moviePause"></button><button id="movieReplay"></button><button id="movieRate">1×</button><button id="movieExit"></button></div><progress max="1" value="0"></progress></div>';
    const get=s=>stage.querySelector(s), view=get('.movieView'), heading=get('b'),caption=get('[role=status]'),bar=get('progress');
    const pause=get('#moviePause'),again=get('#movieReplay'),rate=get('#movieRate'),leave=get('#movieExit');
    const name=mode==='research'?t('Investigación · simulación','Research · simulation'):t('Simulación · sin envíos','Simulation · no data sent');
    let frame,paused=false,done=false,speed=1;
    const label=()=>pause.textContent=paused?t('▶ Continuar','▶ Resume'):t('Ⅱ Pausa','Ⅱ Pause');
    function send(){if(frame?.contentWindow)frame.contentWindow.postMessage({type:'excovery-movie-control',paused,speed},'*');}
    function start(){
      done=paused=false;pause.disabled=false;label();bar.value=0;
      heading.textContent=name;caption.textContent=t('Abriendo una copia del experimento…','Opening a copy of the experiment…');
      frame=document.createElement('iframe');frame.setAttribute('sandbox','allow-scripts');
      frame.title=t('Laboratorio de demostración','Demonstration lab');frame.tabIndex=-1;
      frame.setAttribute('allow','camera \'none\'; microphone \'none\'; clipboard-read \'none\'; clipboard-write \'none\'');
      frame.referrerPolicy='no-referrer';frame.src=url.href;
      view.replaceChildren(frame);
    }
    function onMessage(event){
      const o=event.data;
      if(!frame||event.source!==frame.contentWindow||o?.type!=='excovery-movie-frame')return;
      if(o.ready){send();return;}
      if(typeof o.message==='string')caption.textContent=o.message.slice(0,400);
      if(Number.isFinite(o.progress))bar.value=Math.min(1,Math.max(0,o.progress));
      if(Number.isInteger(o.step)&&Number.isInteger(o.count))heading.textContent=name+'   ·   '+o.step+' / '+o.count;
      if(o.done){done=true;pause.disabled=true;bar.value=1;again.focus({preventScroll:true});}
    }
    function setPaused(p){if(done)return;paused=p;label();send();}
    function hide(){if(document.hidden)setPaused(true);}
    pause.onclick=()=>setPaused(!paused);
    again.textContent=t('↺ Repetir','↺ Replay');again.onclick=start;
    rate.title=t('Velocidad de reproducción','Playback speed');
    rate.setAttribute('aria-label',rate.title);rate.onclick=()=>{speed=speed===1?2:speed===2? .75:1;rate.textContent=speed+'×';send();};
    leave.textContent=t('Salir ×','Exit ×');leave.onclick=()=>stage.close();
    window.addEventListener('message',onMessage);
    document.addEventListener('visibilitychange',hide);
    stage.addEventListener('keydown',e=>{e.stopPropagation();if(e.code==='Space'&&e.target===stage){e.preventDefault();pause.click();}});
    stage.addEventListener('close',()=>{
      document.removeEventListener('visibilitychange',hide);window.removeEventListener('message',onMessage);
      view.replaceChildren();frame=null;stage.remove();document.documentElement.classList.remove('hasMovie');
      launch?.focus({preventScroll:true});
    },{once:true});
    document.body.append(stage);document.documentElement.classList.add('hasMovie');
    stage.showModal();start();pause.focus({preventScroll:true});
  }
  window.playLabSimulation=playSimulation;
  document.addEventListener('click',e=>{
    const trigger=e.target.closest('[data-simulation]');
    if(trigger&&trigger.dataset.simulation){e.preventDefault();playSimulation(trigger.dataset.simulation,trigger.lang||document.documentElement.lang,trigger,trigger.dataset.mode);}
  });
})();

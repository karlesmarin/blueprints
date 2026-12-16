/* Claude Opus 5.5, agente de blueprint. Ducci III: port del constructor y del estilo de GHU X (Codex GPT-6). Sin publicación ni certificación integral. */
/* © 2026 Carles Marín. Offline reader controls for the English blueprint. */
(() => {
  "use strict";
  const one = (selector, root=document) => root.querySelector(selector);
  const all = (selector, root=document) => Array.from(root.querySelectorAll(selector));
  const body=document.body;
  const lang=new URLSearchParams(location.search).get("lang");
  if(lang==="es")for(const a of all('a[href*="lab/"][href*="?lang=en"]'))a.href=a.getAttribute("href").replace("?lang=en","?lang=es");
  if(lang==="es")for(const a of all('a[href="pdf.html"]'))a.href="pdf_es.html";
  const content=one("#scroller"), help=one("#toc-toggle");
  const embedded=window.parent!==window && new URLSearchParams(location.search).get("panel")==="1";
  if(embedded){
    body.classList.add("embedded");
    document.addEventListener("keydown",ev=>{
      if(ev.key==="Escape")parent.postMessage("ghux-panel-close","*");
    });
  }
  const mobile=matchMedia("(max-width: 1023.98px)");
  function panel(open) {
    body.classList.toggle("show-toc",mobile.matches && open);
    body.classList.toggle("hide-toc",!mobile.matches && !open);
    help.setAttribute("aria-expanded",String(open));
  }
  panel(!mobile.matches);
  mobile.addEventListener("change",()=>panel(!mobile.matches));
  new ResizeObserver(()=>document.documentElement.style.setProperty("--pc-head",
    one("body>header").getBoundingClientRect().height+"px")).observe(one("body>header"));
  help.addEventListener("click",()=>panel(help.getAttribute("aria-expanded")!=="true"));
  for (const button of all("#contents button")) {
    button.addEventListener("click",()=>{
      const list=document.getElementById(button.getAttribute("aria-controls"));
      list.hidden=!list.hidden;
      button.setAttribute("aria-expanded",String(!list.hidden));
    });
  }
  one("#contents").addEventListener("click",e=>{
    if (mobile.matches && e.target.closest("a")) panel(false);
  });
  content.addEventListener("click",()=>{if(mobile.matches)panel(false)});
  window.addEventListener("keydown",ev=>{
    if (ev.key==="Escape" && mobile.matches && body.classList.contains("show-toc")) {
      panel(false); help.focus();
    }
  });
  const primary=one("#contents li.current");
  if (primary && !(mobile.matches)) one("#contents").scrollTop=Math.max(0,primary.offsetTop-170);
  let font=0;
  for (const item of all("button[data-type]")) {
    item.addEventListener("click",()=>{
      font=Math.max(-2,Math.min(5,font+Number(item.dataset.type)));
      document.documentElement.style.setProperty("--scale",String(1+font*.075));requestAnimationFrame(fit);
    });
  }
  for(const badge of all(".evidence-link")) {
    badge.addEventListener("click",ev=>{
      if(ev.ctrlKey||ev.metaKey||ev.shiftKey)return;
      ev.preventDefault();
      const card=badge.closest("article");
      const evidence=one(".evidence",card);
      one(".statement",card).open=evidence.open=true;
      requestAnimationFrame(()=>{
        evidence.scrollIntoView({block:"center"});
        one("summary",evidence).focus({preventScroll:true});
      });
    });
  }
  const modes=all("[data-mode]");
  for (const button of modes) {
    button.addEventListener("click",()=>{
      const on=button.dataset.mode==="explore";
      body.classList.toggle("exploring",on);
      modes.forEach(b=>{
        b.classList.toggle("on",b===button);
        b.setAttribute("aria-pressed",String(b===button));
      });
      const heading=one(".catalog");
      if (heading) heading.scrollIntoView({block:"start"});
    });
  }
  const search=one("#find"), kind=one("#kind"), tag=one("#tag");
  const items=all("[data-node]");
  const normalized=s=>s.toLocaleLowerCase().normalize("NFD").replace(/[\u0300-\u036f]/g,"").trim();
  const index=items.map(x=>normalized(x.dataset.search+" "+x.dataset.tags));
  function filter(reset=false) {
    if (!search) return;
    if (reset) search.value=kind.value=tag.value="";
    const terms=normalized(search.value).split(/\s+/);
    let shown=0;
    for (let i=0;i<items.length;i++) {
      const row=items[i];
      row.hidden=!(terms.every(t=>index[i].includes(t)) &&
        (!kind.value||row.dataset.kind===kind.value) &&
        (!tag.value||row.dataset.tags.split(" ").includes(tag.value)));
      if(!row.hidden)shown++;
    }
    for (const sec of all(".chapter")) sec.hidden=!one("[data-node]:not([hidden])",sec);
    one("#found").value=shown+" / "+items.length;
  }
  if (search) {
    for(const input of [search,kind,tag]) input.addEventListener("input",()=>filter());
    one("#reset").addEventListener("click",()=>{filter(true);search.focus()});
    search.addEventListener("keydown",e=>{
      if(e.key==="Enter") {
        const first=one("[data-node]:not([hidden])");
        if(first) {location.hash=first.id; follow();}
      }
    });
    filter();
  }
  function zoomTools() {
    for (const box of all(".graph-host")) {
      const map=one(".mapa",box), bar=one(".mz-bar",box);
      if(!bar||!map||!map.clientWidth) continue;
      const sections=all("[data-sec]",bar);
      const sec=/^#sec=(\d+)$/.exec(location.hash);
      if(!bar.dataset.localized) {
        bar.dataset.localized="1";
        for (const button of all("button[data-a]",bar)) {
          button.setAttribute("aria-label",button.title);
        }
        sections.forEach((s,i)=>{
          s.title="Zoom to "+s.textContent;
          s.addEventListener("click",()=>{
            sections.forEach(other=>other.classList.toggle("active",other===s));
            if(body.dataset.screen==="mapa" && s.matches(":focus-visible")) {
              history.replaceState(null,"","#sec="+(i+1));
            }
          });
        });
        one('[data-a="fit"]',bar).addEventListener("click",()=>sections.forEach(s=>s.classList.remove("active")));
        for(const node of all("g.node",map)) {
          const a=one("a",node);
          if(!a)continue;
          a.setAttribute("aria-label",a.getAttribute("xlink:title")||node.textContent.trim());
          a.addEventListener("focus",()=>node.dispatchEvent(new MouseEvent("mouseenter")));
          a.addEventListener("blur",()=>node.dispatchEvent(new MouseEvent("mouseleave")));
        }
        const start=sec?+sec[1]-1:(map.clientWidth<540?0:-1);
        if(sections[start])sections[start].click();
      }
    }
  }
  function follow() {
    let key=location.hash.slice(1);
    try { key=decodeURIComponent(key) } catch { return }
    if(!key)return;
    if(/^sec=\d+$/.test(key)) {
      const target=all(".mz-secs button")[+key.slice(4)-1];
      if(target) {target.click(); one("#map")?.scrollIntoView()}
      return;
    }
    const dst=document.getElementById(key);
    if(!dst)return;
    if(dst.hidden||dst.closest("[hidden]"))filter(true);
    const statement=one(".statement",dst);
    if(statement)statement.open=true;
    if(key==="main")content.scrollTop=0;
    else dst.scrollIntoView({block:"start"});
  }
  window.addEventListener("hashchange",follow);
  document.addEventListener("click",ev=>{
    const a=ev.target.closest("a");
    if(a && a.getAttribute("href")?.startsWith("#") && a.hash===location.hash) follow();
  });
  document.addEventListener("toggle",e=>{
    if(e.target.open)requestAnimationFrame(fit);
    if(e.target.matches(".ov-map")&&e.target.open)requestAnimationFrame(zoomTools);
  },true);
  function fit() {
    for (const x of all(".scroll")) {
      const wide=x.scrollWidth>x.clientWidth+1;
      x.classList.toggle("overflow",wide);
      if(wide) {
        x.tabIndex=0;
        x.setAttribute("aria-label","Scroll horizontally");
      } else {
        x.removeAttribute("tabindex"); x.removeAttribute("aria-label");
      }
    }
  }
  window.addEventListener("resize",fit);
  const ready=async()=>{
    zoomTools();
    follow();
    if(window.MathJax?.startup?.promise) {
      await MathJax.startup.promise;
      await MathJax.typesetPromise([one("main")]);
    }
    await document.fonts.ready;
    fit();
    follow();
    body.dataset.ready="1";
  };
  if(document.readyState==="loading")document.addEventListener("DOMContentLoaded",ready,{once:true});
  else ready();
})();

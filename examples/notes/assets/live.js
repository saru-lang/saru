// Shows notes as soon as somebody adds them, on the page with all of them.
const notes = document.getElementById("notes");
if (notes) {
  const live = new WebSocket(location.origin.replace(/^http/, "ws") + "/live");
  live.onmessage = (event) => {
    const note = JSON.parse(event.data);
    const link = document.createElement("a");
    link.href = "/notes/" + note.id;
    link.textContent = note.id;
    const item = document.createElement("li");
    item.append(link, " " + note.text);
    notes.append(item);
  };
}

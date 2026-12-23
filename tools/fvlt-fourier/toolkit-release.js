// This repository also publishes releases for other FVLT projects.
(async function showLatestToolkit() {
  const versionLabel = document.getElementById("release-version");
  const download = document.getElementById("release-download");
  const project = "https://github.com/hypatiaa/FVLT/releases/download/";
  let current = versionLabel.textContent.split(".").map(Number);
  let next = "https://api.github.com/repos/hypatiaa/FVLT/releases?per_page=100";
  try {
    while (next) {
      const response = await fetch(next);
      if (!response.ok) return;
      for (const release of await response.json()) {
        const match = /^fvlt-fourier-v(\d+\.\d+\.\d+)$/.exec(release.tag_name);
        if (!match || release.draft || release.prerelease) continue;
        const version = match[1].split(".").map(Number);
        const difference = version.findIndex((part, i) => part !== current[i]);
        if (difference < 0 || version[difference] < current[difference]) continue;
        const prefix = project + release.tag_name + "/fvlt-fourier-";
        const url = prefix + "mcp-" + match[1] + ".zip";
        const hermes = prefix + "hermes-" + match[1] + ".zip";
        const assets = new Set(release.assets.map(asset => asset.browser_download_url));
        if (!assets.has(url) || !assets.has(hermes)) continue;
        document.getElementById("hermes-download").href = hermes;
        current = version;
        versionLabel.textContent = match[1];
        download.href = url;
      }
      const link = response.headers.get("link") || "";
      next = link.match(/<(https:\/\/api\.github\.com\/[^>]+)>; rel="next"/)?.[1];
    }
  } catch {
    // The static page retains a verified release download when GitHub is offline.
  }
})();

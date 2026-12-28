import {epoch} from "./epoch.mjs";
import {admin} from "./admin.mjs";
import {sync} from "./sync.mjs";
import {replay} from "./replay.mjs";

const cache = new Map();
cache.set("Sync.sol",await sync());
cache.set("Admin.sol",await admin());
cache.set("Epoch.sol",await epoch());
await replay(cache);

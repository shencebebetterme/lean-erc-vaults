import {epoch} from "./epoch.mjs";
import {admin} from "./admin.mjs";
import {sync} from "./sync.mjs";
await sync();
await admin();
await epoch();

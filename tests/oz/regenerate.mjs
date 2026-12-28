import {writeFileSync} from "node:fs";
import {compile} from "./evm.mjs";
import {generate,release} from "./extract.mjs";

writeFileSync("Vault/OZ/Generated.lean", generate(compile("Sync.sol",release).sources));

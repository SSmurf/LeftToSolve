---
name: lefttosolve-send-at-merge
description: 2026-11-29/30 night send-at-merge pipeline for pool statements still in review - manifests, watcher, which early authors update (and so win), pre-send checks, device step
metadata:
  type: project
  modified: 2026-11-30T04:30:00.000Z
---

Route after the dead-claims scan in [[lefttosolve-pool-dead-claims]]: prove statements whose statement PR is still in review and whose author's early proof PR was rejected ("has no Lean statement yet"), stage them, and open our proof PR once the statement merges. Solver 3's listing recipe is in [[lefttosolve-send-at-merge-listing]].

- KEY: PRs are decided in PR-number order, so an early PR that its author updates after the statement merges beats ours. Updaters (push within 2 to 30 min of the merge): marcusbuffett, xor2k (even reopens a closed early PR 6 s after the merge), timlantin, max-otc, Andyi955, caa1982, MattGaiser, ceejcake, yhay81 (our #130594 lost), dogaozden sometimes. Non-updaters so far: Genbox until 30 Nov (but it pushed #88223 for mo-102644 32 s after the merge at 13:45 UTC 30 Nov, so treat Genbox as an updater now; faddat also opens proof PRs at merges; arod19 is an updater too, its early PRs were updated 10 min to 4 h after their merges on 30 Nov), ChaloupeMusic, qdrs, probably DanielZagaynov. zarnab222-dev IS an updater in slow sweeps: its stale early PRs for mo-360868 and mo-294375 were pushed after 02:02 and accepted at 03:29 and 03:53 UTC 11-30 (our #130309 and #130579 lost). Unknown: CydeWeys, rickyrobinett, faddat. marcusbuffett and caa1982 push at the merge minute. Send only when every early PR is by a non-updater, its last commit is before the merge (device checks), and no older live PR exists.
- Fast post-merge provers exist (leyanpan 3 min, max-otc 6 min after a merge). Our merge-to-PR time is about 5 min; handle each watcher exit at once (BATCH=60).
- Statement merges go roughly in PR-number order, about 375 to 560 numbers an hour (some older ones skipped).
- Scripts (cloud, /tmp/claude-0/work/scratch): sw2.sh (watcher; restart with `BATCH=60 sw2.sh sw_sent.txt <3 manifests>` after each exit), prep_send.py <ids> (manifest row and PR states), stale_auth.py <handles>. Pool: /tmp/claude-0/work/pool (ptest.sh = official check.sh).
- Manifests: /mnt/project-files/lefttosolve/solverN/send_at_merge.txt, one line per proof: `id | #stmtPR (author, time) | #rejectedPR | bytes | sha256 | file`. Sent log: solver1/sent_at_merge_log.txt.
- Device step: start_remote_control with "pull branch (head X), bash solver1/batch.sh proofs-any <ids>, fresh exact-title check, check the early PR's last commit time, expected sha256".

- MERGE FRONT (03:30 UTC 11-30): the merger writes verdicts oldest PR first and was at about #93,400, moving about 450 PR numbers an hour. Updaters added: SulkBash, harryxo (re-pushes branches after merges, even with an unchanged file). max-otc updates in sweeps: pushed #92900 76 min after its merge; treat as updater even when stale.
- An early PR updated at any time before the merger reaches OUR PR (days later) still wins, so only authors that never update are safe. Merged statements not in any manifest show up via stale_auth.py <non-updater handles> (mo-295052 found and sent this way at 04:01).
- Best source at 04:30 UTC 11-30: statement PRs with NO early proof PR at all (many by Genbox, 14:00 to 15:00 UTC 11-29, PRs #96.5k to #100k) are often trivial formalizations; 15 proved in an hour, but by 04:30 pramakaisar and arod19 were opening early PRs on the same Genbox statements, and CydeWeys titles its early PRs Prove <id> (prep_send.py catches variant titles; the window grouping does not). Tools: scratchpad winscan2.py, fetchsolo2.py; manifest rows use #none.
- Other finds: merged statements with no proof can be false (mo-193974 disproved with c=1/10, d=3/10); unbowedgod files proofs and disproofs within an hour of merges, so check for them first.

**Why:** a later thread can keep the pipeline running without rebuilding it, and without sending duplicates.
**How to apply:** restart the watcher after every event, check early authors against the lists above, send only the safe ids; prove pending statements whose early author is a non-updater first.

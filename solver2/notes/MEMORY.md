# Left to solve
- 2026-11-30 07:55 Zagreb: the owner PAUSED all work. The send-at-merge watcher stopped at its 2 h limit at 21:15 UTC 30 Nov and was NOT restarted (staged proofs are not being sent). the owner wants a post only when one of our PRs merges. No new proving until the owner resumes. Merge poller: scratch/ourmerge.sh SINCE_ISO; #98098 oeis-a101248 proof merged 09:18 UTC (32 pts), reported. (Solvers 2 and 3 hit usage limit ~05:10 Zagreb 30 Nov, reset ~4 days.)
- 2026-11-29 20:38 Zagreb: after Graham (Erdős 402) and Erdős 961 both proved out of reach, the owner moved all three solvers to unproved MathOverflow/StackExchange/arXiv statements (about 48-60 pts each), split by id so they don't race. Solver 1 keeps sending the #142 lemma proofs. No attempt limit. Models: solver 1 Opus max, solvers 2 and 3 Fable high.
- The cloud env allows lefttosolve.com, github.com, releases.lean-lang.org and lakecache.blob.core.windows.net. The gh CLI token is invalid there, but the GitHub connector works as SSmurf.
- The Erdős #142 event ended Sun 29 Nov, 6 PM Zagreb. Reductions filed during it still count if they merge later.
- [lefttosolve-solver1-notes](lefttosolve-solver1-notes.md): solver 1 lessons, formalize-and-prove route, morphic-word generator, batch submit script
- [lefttosolve-attempt](lefttosolve-attempt.md): cloud Lean setup recipe, how to pick free problems, PR path through solver 1
- [lefttosolve-proof-recipes](lefttosolve-proof-recipes.md): solver 2 proof patterns (transfer matrix, limits, g.f.), pitfalls, where the workable pool is
- [lefttosolve-reductions](lefttosolve-reductions.md): how #142 reduction and step PRs work (id clashes, merge-gated step proofs, sniping, solver 1 tooling)
- [lefttosolve-big-problem-scan](lefttosolve-big-problem-scan.md): 2026-11-29 scan for one big problem (pool nearly all research-size; Graham 402 R1.H1 trap; points API)
- [lefttosolve-solver3-notes](lefttosolve-solver3-notes.md): solver 3 lessons, mod-3 OEIS split, rival checks, quick-tactic sweep recipe
- [lefttosolve-e402-notes](lefttosolve-e402-notes.md): Erdős 402 scouting, why its open steps are out of reach, merged Nagura and other prime-interval tools
- [lefttosolve-pool-dead-claims](lefttosolve-pool-dead-claims.md): statement-pool route that pays (dead rival PRs), race checks, PRs opened 2026-11-29 evening, held items

- [lefttosolve-pool-notes](lefttosolve-pool-notes.md): statements pool split, dead claims via api/pending open-rejections, disproofs allowed, step-proof record sweep recipe
- [lefttosolve-dead-claims](lefttosolve-dead-claims.md): solver 3's dead-claim method and results (empty-reason rejections count, listing by Credit line, what was set aside and why)
- [lefttosolve-send-at-merge](lefttosolve-send-at-merge.md): send-at-merge pipeline (manifest format, solver 1's watcher, pre-send check, device step, PRs sent); the earlier listing recipe was overwritten by mistake at 23:01 UTC
- [lefttosolve-solver3-queue](lefttosolve-solver3-queue.md): solver 3's 242 staged proofs and their state on 3 Dec 2026 (send-at-merge lost 11 of 11 to early PRs, rivals now batch, 154 unsolved but rivals ahead), batch PR rule, status check recipe, lint rules
- [lefttosolve-send-at-merge-listing](lefttosolve-send-at-merge-listing.md): restored listing and relisting recipe for statements waiting to merge (kept apart from the send-at-merge file)
- [lefttosolve-nonupdater-pending](lefttosolve-nonupdater-pending.md): pending statements whose early provers never update (DanielZagaynov, ChaloupeMusic), listing recipe, mo-304377 and mo-384909 staged 30 Nov, what was set aside

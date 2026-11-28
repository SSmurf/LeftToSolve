import sys, math
from fractions import Fraction as F
from q2 import Q
from analyze import analyze, wsum
from specs import SPECS

def fr(x):
    x=F(x)
    if x.denominator==1: return f"({x.numerator} : ℝ)"
    return f"({x.numerator}/{x.denominator} : ℝ)"
def sqname(d):
    d=F(d)
    return f"Real.sqrt {d.numerator}" if d.denominator==1 else f"Real.sqrt ({d.numerator} / {d.denominator})"
def LQ(v):
    if v.b==0: return fr(v.a)
    return f"({fr(v.a)} + {fr(v.b)} * {sqname(v.d)})"
def lst(w): return "["+", ".join(str(c) for c in w)+"]"
def wstr(w): return "".join(str(c) for c in w)
def flat(f,w): return [y for x in w for y in f[x]]

def lean_header(sp):
    ID=sp['id']; n=ID.lower()
    return f"import OMAStatements.S_oeis_{n}\nimport Mathlib\n\nnamespace OMA.S_oeis_{n}\n\n"

def statement(sp):
    ID=sp['id']; n=ID.lower(); Wd=sp['word']; ell=sp['ell']; d=sp['d']
    r=Q(*sp['r'],d); c1=Q(*sp['c1'],d); c2=Q(*sp['c2'],d)
    def SQn(v):  # pretty real literal for the statement
        a,b=F(v.a),F(v.b)
        def num(x):
            return str(x.numerator) if x.denominator==1 else f"{x.numerator} / {x.denominator}"
        if b==0: return num(a) if a>=0 else f"-{num(-a)}"
        sq=f"Real.sqrt {d}"
        bt = sq if b==1 else (f"{num(b)} * {sq}" if b.denominator==1 else f"{sq} / {b.denominator}" if b.numerator==1 else f"{num(b)} * {sq}")
        if b<0:
            nb=-b
            bt = sq if nb==1 else (f"{num(nb)} * {sq}" if nb.denominator==1 else f"{sq} / {nb.denominator}" if nb.numerator==1 else f"{num(nb)} * {sq}")
            if a==0: return f"-({bt})"
            return f"{num(a)} - {bt}"
        if a==0: return bt
        return f"{num(a)} + {bt}"
    R=SQn(r); rtxt=sp['rtxt']
    k=sp['kind']
    if k=='fix':
        s0,s1=wstr(sp['sig'][0]),wstr(sp['sig'][1]); st=sp['start']
        title=f"the n-th {ell} of the fixed point of 0 -> {s0}, 1 -> {s1} stays near n * r"
        wdesc=f"A{Wd[1:]} is the fixed point of the morphism 0 -> {s0}, 1 -> {s1}"
        notes=f"""* Words are lists of the digits 0 and 1 and `sigma` is the morphism.
* `iter k` is the k-th iterate of the morphism applied to the word {st}. The image of {st} starts
  with {st}, so each iterate extends the one before, and their limit is the fixed point (it starts
  {', '.join(str(c) for c in sp['w8'])}, as the data of {Wd}).
* `{Wd} i` is the i-th letter (i >= 1) of the fixed point, read off `iter i`, which has more than
  i letters; any later iterate gives the same letter."""
        defs=f"""/-- The morphism 0 -> {s0}, 1 -> {s1} (only the letters 0 and 1 occur). -/
def sigma : ℕ → List ℕ
  | 0 => {lst(sp['sig'][0])}
  | _ => {lst(sp['sig'][1])}

/-- The k-th iterate of the morphism applied to the word {st}. -/
def iter (k : ℕ) : List ℕ := (fun w : List ℕ => w.flatMap sigma)^[k] [{st}]

/-- {Wd}(i) for i >= 1: the i-th letter of the fixed point, read off `iter i`. -/
def {Wd} (i : ℕ) : ℕ := (iter i).getD (i - 1) 0
"""
    elif k=='lim':
        s0,s1=wstr(sp['sig'][0]),wstr(sp['sig'][1]); par=sp['par']
        par_word = 'even' if par==0 else 'odd'
        idx = '2 * i' if par==0 else '2 * i + 1'
        its=[[0]]
        for _ in range(3): its.append(flat(sp['sig'],its[-1]))
        evo=" -> ".join(wstr(x) for x in its)
        title=f"the n-th {ell} of the {par}-limiting word of 0 -> {s0}, 1 -> {s1} stays near n * r"
        wdesc=f"A{Wd[1:]} is the {par}-limiting word of the morphism 0 -> {s0}, 1 -> {s1}"
        notes=f"""* Words are lists of the digits 0 and 1 and `sigma` is the morphism.
* `iter k` is the k-th iterate of the morphism applied to the word 0:
  {evo} -> ...
  The iterates with an even number of steps start with 0 and each extends the previous even one;
  those with an odd number of steps start with 1 and each extends the previous odd one. As in the
  comment of {Wd}, the {par}-limiting word is the limit of the iterates with an {par_word} number of
  steps (it starts {', '.join(str(c) for c in sp['w8'])}, as the data of {Wd}).
* `{Wd} i` is the i-th letter (i >= 1) of that word, read off `iter ({idx})`, which has more
  than i letters; any later iterate of the same parity gives the same letter."""
        defs=f"""/-- The morphism 0 -> {s0}, 1 -> {s1} (only the letters 0 and 1 occur). -/
def sigma : ℕ → List ℕ
  | 0 => {lst(sp['sig'][0])}
  | _ => {lst(sp['sig'][1])}

/-- The k-th iterate of the morphism applied to the word 0. -/
def iter (k : ℕ) : List ℕ := (fun w : List ℕ => w.flatMap sigma)^[k] [0]

/-- {Wd}(i) for i >= 1: the i-th letter of the {par}-limiting word, read off `iter ({idx})`. -/
def {Wd} (i : ℕ) : ℕ := (iter ({idx})).getD (i - 1) 0
"""
    else:
        p0,p1=wstr(sp['phi'][0]),wstr(sp['phi'][1])
        title=f"the n-th {ell} of the {{0->{p0}, 1->{p1}}}-transform of the Fibonacci word stays near n * r"
        wdesc=f"A{Wd[1:]} is the {{0->{p0}, 1->{p1}}}-transform of the infinite Fibonacci word A003849"
        notes=f"""* Words are lists of the digits 0 and 1. `fibSigma` is the Fibonacci morphism 0 -> 01, 1 -> 0
  and `fib k` is its k-th iterate applied to the word 0; each iterate extends the one before, and
  their limit is the infinite Fibonacci word A003849 = 0, 1, 0, 0, 1, 0, 1, 0, ...
* `phi` is the transform: every 0 is replaced by {p0} and every 1 by {p1}.
* `{Wd} i` is the i-th letter (i >= 1) of the transformed word, read off the image of `fib i`,
  which has more than i letters; any later iterate gives the same letter (the word starts
  {', '.join(str(c) for c in sp['w8'])}, as the data of {Wd})."""
        defs=f"""/-- The Fibonacci morphism 0 -> 01, 1 -> 0 (only the letters 0 and 1 occur). -/
def fibSigma : ℕ → List ℕ
  | 0 => [0, 1]
  | _ => [0]

/-- The k-th iterate of the Fibonacci morphism applied to the word 0. -/
def fib (k : ℕ) : List ℕ := (fun w : List ℕ => w.flatMap fibSigma)^[k] [0]

/-- The transform 0 -> {p0}, 1 -> {p1}. -/
def phi : ℕ → List ℕ
  | 0 => {lst(sp['phi'][0])}
  | _ => {lst(sp['phi'][1])}

/-- {Wd}(i) for i >= 1: the i-th letter of the transformed Fibonacci word. -/
def {Wd} (i : ℕ) : ℕ := ((fib i).flatMap phi).getD (i - 1) 0
"""
    RL={'A284370':'(3 + Real.sqrt 3) / 2','A284676':'(-1 + Real.sqrt 13) / 2','A284679':'(-1 + Real.sqrt 13) / 2',
        'A284853':'1 + Real.sqrt 3','A285033':'1 + Real.sqrt 2','A285036':'1 + Real.sqrt 2',
        'A285081':'(3 + Real.sqrt 5) / 2','A285084':'(3 + Real.sqrt 5) / 2','A285207':'1 + Real.sqrt 3',
        'A285210':'1 + Real.sqrt 3','A285342':'2 + Real.sqrt 2','A285420':'(1 + Real.sqrt 3) / 2',
        'A285423':'(1 + Real.sqrt 3) / 2','A287676':'4 - Real.sqrt 5','A287724':'4 - Real.sqrt 5',
        'A287727':'(15 - Real.sqrt 5) / 10'}
    RL.update(globals().get('RL_EXTRA',{}))
    RL.update({'A284535':'Real.sqrt 3','A284589':'(3 + Real.sqrt 3) / 2','A285597':'(5 + Real.sqrt 17) / 2','A285600':'(5 + Real.sqrt 17) / 2'})
    if 'rlean' in sp:
        Rp=f"({sp['rlean']})"; C1=sp['c1lean']; C2=sp['c2lean']
    else:
        Rp=f"({RL[ID]})"
        C1=SQn(c1); C2=SQn(c2) if c2.b==0 else (RL[ID] if c2==r else SQn(c2))
        assert c1.b==0
    a8=", ".join(str(x) for x in sp['a8'])
    if sp.get('mode')=='limit':
        title=title.replace(' stays near n * r','').replace('the n-th','a(n)/n -> r for the n-th')
        mainnote=f"""* `main` states that a(n)/n converges to {rtxt} in the reals (`Filter.Tendsto` along
  `Filter.atTop`). The term at n = 0 (a division by zero, which is 0 in Lean) plays no role in the
  limit."""
        maindecl=f"""/-- Kimberling's conjecture: a(n)/n tends to r. -/
theorem main :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / n) Filter.atTop (nhds {Rp}) := by
  sorry"""
    else:
        mainnote=f"""* `main` states both strict inequalities in the reals, with `Real.sqrt`, for every n >= 1, with
  r = {rtxt} as in the entry."""
        maindecl=f"""/-- Kimberling's conjecture. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    {C1} < (n : ℝ) * {Rp} - a n ∧
      (n : ℝ) * {Rp} - a n < {C2} := by
  sorry"""
    return f"""import Mathlib

/-!
# OEIS {ID}: {title}

Source: https://oeis.org/{ID} (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with Claude Code, submitted by @SSmurf.

Entry (Clark Kimberling, {sp['date']}), offset 1: {sp['name']}
Comment: {sp['conj']}
{wdesc}.

Formalization notes:
{notes}
* `a n` is the n-th (n >= 1) position i >= 1 with {Wd}(i) = {ell}, counted from 1 as in the
  entry: `Nat.nth` of that set of positions at index n - 1. The first terms are
  a(1..8) = {a8}, the entry's data.
{mainnote}{sp.get('extra','')}
-/

namespace OMA.S_oeis_{n}

{defs}
/-- {ID}(n) for n >= 1: the position of the n-th {ell} in {Wd}. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun i => 1 ≤ i ∧ {Wd} i = {ell}) (n - 1)

{maindecl}

end OMA.S_oeis_{n}
""", (C1,C2,Rp)

def proof(sp, res, stm):
    C1,C2,Rp=stm
    ID=sp['id']; n=ID.lower(); Wd=sp['word']; ell=sp['ell']; d=sp['d']
    r=Q(*sp['r'],d); ex=res['exact']; att=res['att']; wts=res['wts']; mu=res['mu']
    SQ=sqname(d)
    out=[lean_header(sp), open('generic.lean').read(), "\n"]
    s=math.isqrt(F(d).numerator*10**18//F(d).denominator)
    DL=str(d) if F(d).denominator==1 else f"{F(d).numerator} / {F(d).denominator}"
    out.append(f"""theorem hs_sq : {SQ} * {SQ} = ({DL} : ℝ) := Real.mul_self_sqrt (by norm_num)

theorem s_lo : ({s} / 1000000000 : ℝ) < {SQ} := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

theorem s_hi : {SQ} < ({s+1} / 1000000000 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

""")
    lev=sp['levels']
    nm={L:str(L) for L in lev}
    def P(L): return LQ(wts[L][0])
    def Qw(L): return LQ(wts[L][1])
    def rel(k,side): return '≤' if att.get((k,side)) else '<'
    def Bbody(L,x,e='e'):
        k=(L,x)
        return f"{LQ(ex[(k,'lo')])} {rel(k,'lo')} {e} ∧ {e} {rel(k,'hi')} {LQ(ex[(k,'hi')])}"
    lowall=min(float(ex[((L,x),'lo')]) for L in lev for x in (0,1))
    for L in lev:
        b0=Bbody(L,0); b1=Bbody(L,1); N=nm[L]
        out.append(f"""/-- The bound on the weight of the letters before a position, by the letter there. -/
def B{N} (e : ℝ) (x : ℕ) : Prop :=
  if x = 0 then {b0}
  else {b1}

theorem B{N}_zero (e : ℝ) : B{N} e 0 ↔ {b0} := by simp [B{N}]

theorem B{N}_one (e : ℝ) : B{N} e 1 ↔ {b1} := by simp [B{N}]

theorem B{N}_succ (e : ℝ) (x : ℕ) : B{N} e (x + 1) ↔ {b1} := by simp [B{N}]

""")
    fname={}
    for i,(s_,t_,f) in enumerate(sp['edges']):
        if sp['kind']=='fibt': fname[i]='fibSigma' if i==0 else 'phi'
        else: fname[i]='sigma'
    def sumstr(L,word):
        t="(0 : ℝ)"
        for y in reversed(word): t=f"{LQ(wts[L][y])} + ({t})"
        return t
    for i,(s_,t_,f) in enumerate(sp['edges']):
        m=mu[i]; MU=LQ(m); fn=fname[i]
        pos = m.sign()>0
        out.append(f"theorem mu{i}_pos : 0 < {'' if pos else '-'}{MU} := by\n  have h1 := s_lo\n  have h2 := s_hi\n  linarith\n\n")
        for x in (0,1):
            lhs=sumstr(t_,f[x]); tgt=wts[s_][x]
            # lhs - rhs = -(m.b*tgt.b)(s^2-d)
            coef=-(m.b*tgt.b)
            if x==0:
                out.append(f"theorem e{i}_0 : W {P(t_)} {Qw(t_)} ({fn} 0) = {MU} * {LQ(tgt)} := by\n  show {lhs} = _\n  linear_combination {fr(coef)} * hs_sq\n\n")
            else:
                out.append(f"theorem e{i}_1 (y : ℕ) : W {P(t_)} {Qw(t_)} ({fn} (y + 1)) = {MU} * {LQ(tgt)} := by\n  show {lhs} = _\n  linear_combination {fr(coef)} * hs_sq\n\n")
        out.append(f"theorem c{i} : ∀ e x, B{nm[s_]} e x → Chk B{nm[t_]} {P(t_)} {Qw(t_)} ({MU} * e) ({fn} x) := by\n  intro e x h\n  have hlo := s_lo\n  have hhi := s_hi\n  have hsq := hs_sq\n  rcases x with _ | x\n")
        for x in (0,1):
            k=(s_,x)
            out.append(f"  · rw [B{nm[s_]}_{'zero' if x==0 else 'succ'}] at h\n    obtain ⟨h1, h2⟩ := h\n")
            for side,hn in (('lo','h1'),('hi','h2')):
                if att.get((k,side)):
                    out.append(f"    have hm{hn[1]} := mul_nonneg (le_of_lt mu{i}_pos) (sub_nonneg.2 {hn})\n")
                else:
                    out.append(f"    have hm{hn[1]} := mul_pos mu{i}_pos (sub_pos.2 {hn})\n")
            parts=[]; refs=[]
            c=f"{MU} * e"
            for y in f[x]:
                parts.append(f"B{nm[t_]} ({c}) {y}")
                refs.append(f"(B{nm[t_]}_{'zero' if y==0 else 'one'} _).2 ⟨?_, ?_⟩")
                c=f"{c} + {LQ(wts[t_][y])}"
            out.append("    show "+" ∧\n      ".join(parts)+" ∧ True\n")
            out.append("    refine ⟨"+", ".join(refs)+", trivial⟩ <;> linarith\n")
        out.append("\n")
    T=sp['target']; PT,QT=P(T),Qw(T)
    k=sp['kind']
    bl,bw=sp['base']
    base_letter=bw[0]
    basechk=f"""    intro L hL
    have hL0 : L = 0 := by
      have : L < 1 := hL
      omega
    subst hL0
    show B{nm[bl]} (0 : ℝ) {base_letter}
    rw [B{nm[bl]}_{'zero' if base_letter==0 else 'one'}]
    have hlo := s_lo
    have hhi := s_hi
    constructor <;> linarith
"""
    if k in('fix','lim'):
        out.append("""theorem sig_bin : ∀ x, ∀ y ∈ sigma x, y ≤ 1 := by
  intro x y hy
  rcases x with _ | x <;> simp [sigma] at hy <;> omega

theorem sig_ne : ∀ x, sigma x ≠ [] := by
  intro x
  rcases x with _ | x <;> simp [sigma]

theorem iter_succ (k : ℕ) : iter (k + 1) = (iter k).flatMap sigma := by
  unfold iter
  rw [Function.iterate_succ_apply']

theorem iter_bin (k : ℕ) : ∀ y ∈ iter k, y ≤ 1 := by
  cases k with
  | zero => simp [iter]
  | succ k => rw [iter_succ]; exact bin_flatMap sigma sig_bin _

""")
    if k=='fix':
        st=sp['start']; t0=sp['sig'][st][1:]
        assert sp['sig'][st][0]==st and t0
        out.append(f"""/-- The word used for position i is `iter i`. -/
def w (k : ℕ) : List ℕ := iter k

theorem w_chain : Chain w :=
  chain_of (fun u => u.flatMap sigma) (fun _ _ => List.flatMap_append)
    (flatMap_ne sigma sig_ne) w iter_succ {lst(t0)} (by simp) (by rfl)

theorem w_bin (k : ℕ) : ∀ y ∈ w k, y ≤ 1 := iter_bin k

theorem bound (k : ℕ) : Bnd B0 {PT} {QT} (w k) := by
  induction k with
  | zero =>
{basechk}  | succ k ih =>
    show Bnd B0 _ _ (iter (k + 1))
    rw [iter_succ]
    exact Bnd_step sigma _ _ _ _ _ B0 B0 e0_0 e0_1 c0 _ ih

""")
    elif k=='lim':
        par=sp['par']; sig=sp['sig']
        w0=[0] if par==0 else sig[0]
        w1=flat(sig,flat(sig,w0)); assert w1[:len(w0)]==w0; t0=w1[len(w0):]
        idx='2 * k' if par==0 else '2 * k + 1'
        idx1='2 * (k + 1)' if par==0 else '2 * (k + 1) + 1'
        out.append(f"""/-- The word used for position i. -/
def w (k : ℕ) : List ℕ := iter ({idx})

theorem w_succ (k : ℕ) : w (k + 1) = ((w k).flatMap sigma).flatMap sigma := by
  show iter ({idx1}) = ((iter ({idx})).flatMap sigma).flatMap sigma
  rw [show {idx1} = {idx} + 1 + 1 by ring, iter_succ, iter_succ]

theorem w_chain : Chain w :=
  chain_of (fun u => (u.flatMap sigma).flatMap sigma)
    (fun _ _ => by simp only [List.flatMap_append])
    (fun u hu => flatMap_ne sigma sig_ne _ (flatMap_ne sigma sig_ne u hu)) w w_succ
    {lst(t0)} (by simp) (by rfl)

theorem w_bin (k : ℕ) : ∀ y ∈ w k, y ≤ 1 := iter_bin _

theorem bound_even (j : ℕ) : Bnd B0 {P(0)} {Qw(0)} (iter (2 * j)) := by
  induction j with
  | zero =>
{basechk}  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, iter_succ, iter_succ]
    exact Bnd_step sigma _ _ _ _ _ B1 B0 e1_0 e1_1 c1 _
      (Bnd_step sigma _ _ _ _ _ B0 B1 e0_0 e0_1 c0 _ ih)

""")
        if par==0:
            out.append(f"theorem bound (k : ℕ) : Bnd B0 {PT} {QT} (w k) := bound_even k\n\n")
        else:
            out.append(f"""theorem bound (k : ℕ) : Bnd B1 {PT} {QT} (w k) := by
  show Bnd B1 _ _ (iter (2 * k + 1))
  rw [iter_succ]
  exact Bnd_step sigma _ _ _ _ _ B0 B1 e0_0 e0_1 c0 _ (bound_even k)

""")
    else:
        out.append(f"""theorem fib_bin0 : ∀ x, ∀ y ∈ fibSigma x, y ≤ 1 := by
  intro x y hy
  rcases x with _ | x <;> simp [fibSigma] at hy <;> omega

theorem fib_ne : ∀ x, fibSigma x ≠ [] := by
  intro x
  rcases x with _ | x <;> simp [fibSigma]

theorem phi_bin : ∀ x, ∀ y ∈ phi x, y ≤ 1 := by
  intro x y hy
  rcases x with _ | x <;> simp [phi] at hy <;> omega

theorem phi_ne : ∀ x, phi x ≠ [] := by
  intro x
  rcases x with _ | x <;> simp [phi]

theorem fib_succ (k : ℕ) : fib (k + 1) = (fib k).flatMap fibSigma := by
  unfold fib
  rw [Function.iterate_succ_apply']

theorem fib_chain : Chain fib :=
  chain_of (fun u => u.flatMap fibSigma) (fun _ _ => List.flatMap_append)
    (flatMap_ne fibSigma fib_ne) fib fib_succ [1] (by simp) (by rfl)

/-- The word used for position i. -/
def w (k : ℕ) : List ℕ := (fib k).flatMap phi

theorem w_chain : Chain w := chain_map phi phi_ne fib fib_chain

theorem w_bin (k : ℕ) : ∀ y ∈ w k, y ≤ 1 := bin_flatMap phi phi_bin _

theorem bound_fib (k : ℕ) : Bnd BF {P('F')} {Qw('F')} (fib k) := by
  induction k with
  | zero =>
{basechk}  | succ k ih =>
    rw [fib_succ]
    exact Bnd_step fibSigma _ _ _ _ _ BF BF e0_0 e0_1 c0 _ ih

theorem bound (k : ℕ) : Bnd BO {PT} {QT} (w k) :=
  Bnd_step phi _ _ _ _ _ BF BO e1_0 e1_1 c1 _ (bound_fib k)

""")
    BT=f"B{nm[T]}"
    LIMIT = sp.get('mode')=='limit'
    LIMPROOF=""
    if LIMIT:
        L_,la,H_,ha=res['range']
        CC=int(math.ceil(max(abs(float(L_)),abs(float(H_)))))+1
        C1=f"-{CC}"; C2=f"{CC}"
        LIMPROOF=f"""
theorem conjecture :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / n) Filter.atTop (nhds {Rp}) := by
  have h1 : Filter.Tendsto (fun n : ℕ => {Rp} - ({CC} : ℝ) / (n : ℝ)) Filter.atTop (nhds {Rp}) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat ({CC} : ℝ)).const_sub {Rp}
    simpa using this
  have h2 : Filter.Tendsto (fun n : ℕ => {Rp} + ({CC} : ℝ) / (n : ℝ)) Filter.atTop (nhds {Rp}) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat ({CC} : ℝ)).const_add {Rp}
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hb := (bounds n hn).2
    rw [le_div_iff₀ hn']
    have e : ({Rp} - ({CC} : ℝ) / (n : ℝ)) * n = {Rp} * n - {CC} := by
      field_simp
    rw [e]
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hb := (bounds n hn).1
    rw [div_le_iff₀ hn']
    have e : ({Rp} + ({CC} : ℝ) / (n : ℝ)) * n = {Rp} * n + {CC} := by
      field_simp
    rw [e]
    linarith
"""
    LO=F(math.floor(min(float(ex[((T,x),'lo')]) for x in (0,1)))-1)
    R=LQ(r)
    if ell==0:
        hW="have hW := W_count0 {P} {Q} ((w K).take L)".format(P=PT,Q=QT)
    else:
        hW="have hW := W_count1 {P} {Q} ((w K).take L) (fun y hy => w_bin K y (List.mem_of_mem_take hy))".format(P=PT,Q=QT)
    out.append(f"""theorem B_low (e : ℝ) (x : ℕ) (h : {BT} e x) : {fr(LO)} ≤ e := by
  have hlo := s_lo
  have hhi := s_hi
  rcases x with _ | x
  · rw [{BT}_zero] at h
    linarith [h.1]
  · rw [{BT}_succ] at h
    linarith [h.1]

theorem r_pos : 0 < {R} := by
  have hlo := s_lo
  have hhi := s_hi
  linarith

theorem w_low (K L : ℕ) (hL : L < (w K).length) :
    {fr(LO)} ≤ {R} * (((w K).take L).count {ell} : ℝ) - L := by
  have hb := B_low _ _ (bound K L hL)
  {hW}
  rw [List.length_take, min_eq_left hL.le] at hW
  rw [hW] at hb
  linarith

theorem {'bounds' if LIMIT else 'conjecture'} : ∀ n : ℕ, 1 ≤ n →
    {C1} < (n : ℝ) * {Rp} - a n ∧ (n : ℝ) * {Rp} - a n < {C2} := by
  intro n hn
  have hinf := chain_inf w w_chain {ell} _ _ r_pos w_low
  obtain ⟨K, L, hL, hl, han, hcnt⟩ := chain_nth w w_chain {ell} hinf n hn
  have han' : a n = L + 1 := han
  have hb := bound K L hL
  rw [hl, {BT}_{'zero' if ell==0 else 'one'}] at hb
  {hW}
  rw [List.length_take, min_eq_left hL.le] at hW
  rw [hW] at hb
  have hn' : (n : ℝ) = (((w K).take L).count {ell} : ℝ) + 1 := by
    rw [← hcnt]
    push_cast
    ring
  have hlo := s_lo
  have hhi := s_hi
  have hsq := hs_sq
  obtain ⟨hb1, hb2⟩ := hb
  rw [han', hn']
  push_cast
  constructor <;> nlinarith
{LIMPROOF}
end OMA.S_oeis_{n}

theorem OMA.solution : type_of% @OMA.S_oeis_{n}.main :=
  OMA.S_oeis_{n}.conjecture
""")
    return "".join(out)

def meta(sp):
    import re
    def rd(n): return open(f'/tmp/claude-0/work/oeis/{n}.seq').read()
    s=rd(sp['id'])
    name=[l[11:].strip() for l in s.splitlines() if l.startswith('%N')][0]
    conj=sp.get('conj_line') or [l[11:].strip() for l in s.splitlines() if l.startswith('%C') and 'onjecture' in l][0]
    auth=[l[11:].strip() for l in s.splitlines() if l.startswith('%A')][0]
    m=re.search(r'([A-Z][a-z]{2} \d\d \d{4})',auth)
    sp['name']=name; sp['conj']=conj; sp['date']=m.group(1); sp['auth']=auth
    data=[int(x) for l in s.splitlines() if l[:2]=='%S' for x in l[11:].split(',') if x.strip()]
    sp['a8']=data[:8]
    ws=rd(sp['word'])
    wd=[int(x) for l in ws.splitlines() if l[:2]=='%S' for x in l[11:].split(',') if x.strip()]
    sp['w8']=wd[:8]
    mm=re.search(r'where r = (.*?)\.?$',conj)
    sp['rtxt']=mm.group(1).strip() if mm else '?'
    if sp.get('mode')=='limit':
        mm=re.search(r'a\(n\)/n -> (.*?)\.?$',conj); sp['rtxt']=mm.group(1).strip()
    if sp['id']=='A285423':
        sp['rtxt']='(1 + sqrt(3))/2'
        sp['extra']="""
* The entry prints r as "(1 + sqrt(3))2"; the division sign is missing. It is read as
  (1 + sqrt(3))/2, the value in the twin entry A285420 (the 0-limiting word of the same morphism,
  with the same conjecture). That is the limit of a(n)/n here, the only value of r for which
  n*r - a(n) can stay bounded."""
    if 'for n' not in conj:
        sp['extra']=sp.get('extra','')+"""
* The entry's comment does not give the range of n; `main` takes every n >= 1, the range of the
  sequence (offset 1)."""

def run_auto(ids):
    import auto
    done=[]
    for id_ in ids:
        sp,why=auto.build('oeis-'+id_)
        if sp is None: print(id_,'SKIP',why); continue
        res=analyze(sp)
        if not res['ok'] or not res['holds']: print(id_,'NOT HOLDS'); continue
        meta(sp)
        st,stm=statement(sp)
        n=sp['id'].lower()
        open(f'/tmp/claude-0/work/open-math-agents/statements/oeis-{n}.lean','w').write(st)
        open(f'/tmp/claude-0/work/open-math-agents/proofs/oeis-{n}.lean','w').write(proof(sp,res,stm))
        done.append(n)
    print('written',len(done))

if __name__=='__main__' and len(sys.argv)>1 and sys.argv[1]=='auto':
    run_auto(sys.argv[2:]); sys.exit()
if __name__=='__main__':
    want=sys.argv[1:]
    from specs import LIMSPECS
    for sp in SPECS+LIMSPECS:
        if want and sp['id'] not in want: continue
        res=analyze(sp)
        if not res['ok'] or not res['holds']:
            print(sp['id'],'SKIP'); continue
        meta(sp)
        st,stm=statement(sp)
        n=sp['id'].lower()
        open(f'/tmp/claude-0/work/open-math-agents/statements/oeis-{n}.lean','w').write(st)
        open(f'/tmp/claude-0/work/open-math-agents/proofs/oeis-{n}.lean','w').write(proof(sp,res,stm))
        print(sp['id'],'written', sp['date'], '|', sp['conj'], '|', sp['rtxt'])

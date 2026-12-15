module
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace NonSpecialProduct

abbrev Series (σ : Type) := List σ → ℚ

def star (f g : Series σ) : Series σ
  | [] => f [] * g []
  | a :: w => f (a :: w) ^ 2

def deriv (a : σ) (f : Series σ) : Series σ := fun w => f (a :: w)

theorem star_rule (f g : Series σ) (a : σ) :
    deriv a (star f g) = star (deriv a f) (deriv a f) := by
  funext w
  cases w <;> simp [deriv, star, pow_two]

theorem star_unique (S : Series σ → Series σ → Series σ)
    (h0 : ∀ f g, S f g [] = f [] * g [])
    (hd : ∀ a f g, deriv a (S f g) = S (deriv a f) (deriv a f)) :
    S = @star σ := by
  funext f g w
  induction w generalizing f g with
  | nil => exact h0 f g
  | cons a w ih =>
    have h := congrFun (hd a f g) w
    change S f g (a :: w) = _ at h
    rw [h, ih, ← star_rule]
    rfl

theorem star_not_comm (a : σ) : ¬ ∀ f g : Series σ, star f g = star g f := by
  intro h
  have h' := congrFun (h (fun _ => 1) (fun _ => 0)) [a]
  norm_num [star] at h'

inductive Term (ι : Type)
  | var : ι → Term ι
  | zero : Term ι
  | scale : ℚ → Term ι → Term ι
  | add : Term ι → Term ι → Term ι
  | prod : Term ι → Term ι → Term ι

namespace Term

def extend (D : ι → Term ι) : Term ι → Term ι
  | .var i => D i
  | .zero => .zero
  | .scale c t => .scale c (extend D t)
  | .add t s => .add (extend D t) (extend D s)
  | .prod t _ => .prod (extend D t) (extend D t)

def eval (b : Bool) (z : ι → ℚ) : Term ι → ℚ
  | .var i => z i
  | .zero => 0
  | .scale c t => c * eval b z t
  | .add t s => eval b z t + eval b z s
  | .prod t s => if b then eval b z t ^ 2 else eval b z t * eval b z s

noncomputable def poly (b : Bool) : Term ι → MvPolynomial ι ℚ
  | .var i => .X i
  | .zero => 0
  | .scale c t => .C c * poly b t
  | .add t s => poly b t + poly b s
  | .prod t s => if b then poly b t ^ 2 else poly b t * poly b s

theorem eval_poly (b : Bool) (z : ι → ℚ) (t : Term ι) :
    MvPolynomial.eval z (poly b t) = eval b z t := by
  induction t <;> cases b <;> simp_all [poly, eval]

theorem eval_extend (D : ι → Term ι) (b : Bool) (z : ι → ℚ) (t : Term ι) :
    eval b z (extend D t) = eval true (fun i => eval b z (D i)) t := by
  induction t <;> cases b <;> simp_all [eval, extend, pow_two]

end Term

structure Machine (σ ι : Type) where
  output : ι → ℚ
  next : σ → ι → Term ι

namespace Machine

def semantics (A : Machine σ ι) : List σ → Term ι → ℚ
  | [], t => t.eval false A.output
  | a :: w, t => A.semantics w (t.extend (A.next a))

def vector (A : Machine σ ι) : List σ → ι → ℚ
  | [] => A.output
  | a :: w => fun i => (A.next a i).eval (!w.isEmpty) (A.vector w)

theorem semantics_vector (A : Machine σ ι) (w : List σ) (t : Term ι) :
    A.semantics w t = t.eval (!w.isEmpty) (A.vector w) := by
  induction w generalizing t with
  | nil => rfl
  | cons a w ih =>
    change A.semantics w (t.extend (A.next a)) =
      t.eval true (fun i => (A.next a i).eval (!w.isEmpty) (A.vector w))
    rw [ih, Term.eval_extend]

def squareMachine : Machine σ Unit :=
  ⟨fun _ => 2, fun _ _ => .prod (.var ()) (.var ())⟩

theorem square_vector (w : List σ) :
    (squareMachine : Machine σ Unit).vector w () = (2 : ℚ) ^ (2 ^ w.length : ℕ) := by
  induction w with
  | nil => norm_num [vector, squareMachine]
  | cons a w ih =>
    change (Term.prod (.var ()) (.var ())).eval (!w.isEmpty) (squareMachine.vector w) = _
    cases !w.isEmpty <;> simp [Term.eval, ih, List.length_cons, pow_succ, pow_mul]

theorem square_semantics (w : List σ) :
    squareMachine.semantics w (.var ()) = (2 : ℚ) ^ (2 ^ w.length : ℕ) := by
  rw [semantics_vector]
  exact square_vector w

end Machine
end NonSpecialProduct

namespace NonSpecialProduct

section Certificates

variable {R K σ : Type} [CommRing R] [CommRing K]

def pull (E : σ → R →+* R) (p : R) : List σ → R
  | [] => p
  | a :: w => pull E (E a p) w

theorem pull_append (E : σ → R →+* R) (p : R) (u v : List σ) :
    pull E p (u ++ v) = pull E (pull E p u) v := by
  induction u generalizing p with
  | nil => rfl
  | cons a u ih => exact ih (E a p)

def Certificate (E : σ → R →+* R) (z : R →+* K) (p : R) (G : Finset R) : Prop :=
  p ∈ Ideal.span (G : Set R) ∧
  (∀ g ∈ G, z g = 0) ∧
  (∀ a g, g ∈ G → E a g ∈ Ideal.span (G : Set R))

theorem certificate_spec [IsNoetherianRing R] (E : σ → R →+* R) (z : R →+* K) (p : R) :
    (∀ w, z (pull E p w) = 0) ↔ ∃ G, Certificate E z p G := by
  constructor
  · intro h
    let I : Ideal R := Ideal.span (Set.range (pull E p))
    have hI : I ≤ RingHom.ker z :=
      Ideal.span_le.mpr (by rintro _ ⟨w, rfl⟩; exact h w)
    have hE (a : σ) : I ≤ Ideal.comap (E a) I := by
      apply Ideal.span_le.mpr
      rintro _ ⟨w, rfl⟩
      change E a (pull E p w) ∈ I
      apply Ideal.subset_span
      exact ⟨w ++ [a], pull_append E p w [a]⟩
    obtain ⟨G, hG⟩ := I.fg_of_isNoetherianRing
    have hG' : Ideal.span (G : Set R) = I := hG
    have hg (g : R) (hg : g ∈ G) : g ∈ I :=
      hG' ▸ Ideal.subset_span (show g ∈ (G : Set R) from hg)
    refine ⟨G, ?_, fun g hmem => hI (hg g hmem), ?_⟩
    · rw [hG']
      exact Ideal.subset_span ⟨[], rfl⟩
    · intro a g hmem
      rw [hG']
      exact hE a (hg g hmem)
  · rintro ⟨G, hstart, hzero, hclosed⟩
    let I := Ideal.span (G : Set R)
    have hI : I ≤ RingHom.ker z := Ideal.span_le.mpr hzero
    have hE (a : σ) : I ≤ Ideal.comap (E a) I :=
      Ideal.span_le.mpr (fun g hg => hclosed a g hg)
    have hmem (w : List σ) (q : R) (hq : q ∈ I) : pull E q w ∈ I := by
      induction w generalizing q with
      | nil => exact hq
      | cons a w ih => exact ih (E a q) (hE a hq)
    exact fun w => hI (hmem w p hstart)

end Certificates

namespace Machine

noncomputable def endo (A : Machine σ ι) (a : σ) : MvPolynomial ι ℚ →+* MvPolynomial ι ℚ :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i => (A.next a i).poly true)

theorem eval_endo (A : Machine σ ι) (a : σ) (z : ι → ℚ) (p : MvPolynomial ι ℚ) :
    MvPolynomial.eval z (A.endo a p) =
      MvPolynomial.eval (fun i => (A.next a i).eval true z) p := by
  change (MvPolynomial.eval z).comp (A.endo a) p = _
  have he : (MvPolynomial.eval z).comp (A.endo a) =
      MvPolynomial.eval (fun i => (A.next a i).eval true z) := by
    ext <;> simp [endo, Term.eval_poly]
  rw [he]

theorem evaluate_pull (A : Machine σ ι) (w : List σ) (a : σ) (p : MvPolynomial ι ℚ) :
    MvPolynomial.eval (A.vector [a]) (pull A.endo p w) =
      MvPolynomial.eval (A.vector (w ++ [a])) p := by
  induction w generalizing p with
  | nil => rfl
  | cons b w ih =>
    change MvPolynomial.eval (A.vector [a]) (pull A.endo (A.endo b p) w) = _
    rw [ih, eval_endo]
    have h : (w ++ [a]).isEmpty = false := by cases w <;> rfl
    simp only [List.cons_append, vector, h, Bool.not_false]

theorem equiv_certificate [Finite ι] (A : Machine σ ι) (t s : Term ι) :
    (∀ w, A.semantics w t = A.semantics w s) ↔
    A.semantics [] t = A.semantics [] s ∧
      ∀ a, ∃ G, Certificate A.endo (MvPolynomial.eval (A.vector [a]))
        (t.poly true - s.poly true) G := by
  have h (w : List σ) (a : σ) : (w ++ [a]).isEmpty = false := by cases w <;> rfl
  have bridge (w : List σ) (a : σ) :
      MvPolynomial.eval (A.vector [a]) (pull A.endo (t.poly true - s.poly true) w) = 0 ↔
      A.semantics (w ++ [a]) t = A.semantics (w ++ [a]) s := by
    simp only [evaluate_pull, map_sub, Term.eval_poly, semantics_vector, h, Bool.not_false,
      sub_eq_zero]
  constructor
  · intro H
    exact ⟨H [], fun a => (certificate_spec ..).mp (fun w => (bridge w a).mpr (H _))⟩
  · rintro ⟨H, HC⟩ w
    induction w using List.reverseRecOn with
    | nil => exact H
    | append_singleton w a _ => exact (bridge w a).mp ((certificate_spec ..).mpr (HC a) w)

end Machine
end NonSpecialProduct

namespace NonSpecialProduct

inductive Lin (ι : Type)
  | var : ι → Lin ι
  | zero : Lin ι
  | scale : ℚ → Lin ι → Lin ι
  | add : Lin ι → Lin ι → Lin ι

namespace Lin

def term : Lin ι → Term ι
  | .var i => .var i
  | .zero => .zero
  | .scale c t => .scale c t.term
  | .add t s => .add t.term s.term

theorem eval_flag (t : Lin ι) (b : Bool) (z : ι → ℚ) :
    t.term.eval b z = t.term.eval false z := by
  induction t <;> simp_all [term, Term.eval]

def mass : Lin ι → ℚ
  | .var _ => 1
  | .zero => 0
  | .scale c t => |c| * t.mass
  | .add t s => t.mass + s.mass

theorem mass_nonneg (t : Lin ι) : 0 ≤ t.mass := by
  induction t <;> simp only [mass] <;> positivity

theorem eval_bound (t : Lin ι) (z : ι → ℚ) (b : Bool) {M : ℚ}
    (_hM : 0 ≤ M) (h : ∀ i, |z i| ≤ M) : |t.term.eval b z| ≤ t.mass * M := by
  induction t with
  | var i => simpa [term, Term.eval, mass] using h i
  | zero => simp [term, Term.eval, mass]
  | scale c t ih =>
    simp only [term, Term.eval, mass, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (abs_nonneg _)
  | add t s iht ihs =>
    simp only [term, Term.eval, mass, add_mul]
    exact (abs_add_le _ _).trans (add_le_add iht ihs)

end Lin

def rationalSeries (f : Series σ) : Prop :=
  ∃ (n : ℕ) (z : Fin n → ℚ) (D : σ → Fin n → Lin (Fin n)) (t : Lin (Fin n)),
    ∀ w, f w = (Machine.mk z (fun a i => (D a i).term)).semantics w t.term

def finiteSeries (f : Series σ) : Prop :=
  ∃ (n : ℕ) (A : Machine σ (Fin n)) (t : Term (Fin n)),
    ∀ w, f w = A.semantics w t

theorem rational_in_finite (f : Series σ) (h : rationalSeries f) : finiteSeries f := by
  obtain ⟨n, z, D, t, ht⟩ := h
  exact ⟨n, ⟨z, fun a i => (D a i).term⟩, t.term, ht⟩

open scoped BigOperators

theorem rational_growth (f : Series σ) (hf : rationalSeries f) (a : σ) :
    ∃ C : ℚ, 2 ≤ C ∧ ∀ n : ℕ, |f (List.replicate n a)| ≤ C ^ (n + 2) := by
  obtain ⟨d, z, D, t, ht⟩ := hf
  let A : Machine σ (Fin d) := ⟨z, fun a i => (D a i).term⟩
  let C : ℚ := 2 + (∑ i, |z i|) + (∑ i, (D a i).mass) + t.mass
  have hp : 0 ≤ ∑ i, |z i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hq : 0 ≤ ∑ i, (D a i).mass := Finset.sum_nonneg fun _ _ => Lin.mass_nonneg _
  have ht0 := t.mass_nonneg
  have hC : 2 ≤ C := by dsimp [C]; linarith
  have hC0 : 0 ≤ C := by linarith
  have hA i : |z i| ≤ C := by
    have h := Finset.single_le_sum (f := fun i => |z i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)
    dsimp [C]; linarith
  have hD i : (D a i).mass ≤ C := by
    have h := Finset.single_le_sum (f := fun i => (D a i).mass)
      (fun _ _ => Lin.mass_nonneg _) (Finset.mem_univ i)
    dsimp [C]; linarith
  have hvec (n : ℕ) (i : Fin d) :
      |A.vector (List.replicate n a) i| ≤ C ^ (n + 1) := by
    induction n generalizing i with
    | zero => simpa [Machine.vector, A] using hA i
    | succ n ih =>
      rw [List.replicate_succ]
      change |(D a i).term.eval _ (A.vector (List.replicate n a))| ≤ _
      calc
        _ ≤ (D a i).mass * C ^ (n + 1) :=
          (D a i).eval_bound _ _ (pow_nonneg hC0 _) ih
        _ ≤ C ^ (n + 1) * C := by
          rw [mul_comm (C ^ (n + 1)) C]
          exact mul_le_mul_of_nonneg_right (hD i) (pow_nonneg hC0 _)
        _ = _ := (pow_succ C (n + 1)).symm
  refine ⟨C, hC, fun n => ?_⟩
  rw [ht, Machine.semantics_vector]
  change |t.term.eval _ (A.vector (List.replicate n a))| ≤ _
  calc
    _ ≤ t.mass * C ^ (n + 1) := t.eval_bound _ _ (pow_nonneg hC0 _) (hvec n)
    _ ≤ C ^ (n + 1) * C := by
      rw [mul_comm (C ^ (n + 1)) C]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hC0 _)
      dsimp [C]; linarith
    _ = _ := (pow_succ C (n + 1)).symm

theorem square_domination_aux (m : ℕ) : (m + 4) ^ 2 ≤ (2 : ℕ) ^ (m + 4) := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [show m + 1 + 4 = (m + 4) + 1 by omega, pow_succ (2 : ℕ) (m + 4)]
    have hl : ((m + 4) + 1) ^ 2 ≤ (m + 4) ^ 2 * 2 := by
      nlinarith only [Nat.zero_le m, Nat.zero_le (m*m)]
    exact hl.trans (Nat.mul_le_mul_right 2 ih)

theorem double_exp_not_rational (a : σ) :
    ¬ rationalSeries (fun w : List σ => (2 : ℚ) ^ (2 ^ w.length : ℕ)) := by
  intro H
  obtain ⟨C, hC, hbound⟩ := rational_growth _ H a
  obtain ⟨k, hk⟩ := exists_nat_gt C
  let n := k + 4
  have hCp : 0 ≤ C := by linarith
  have hk2 : (k : ℚ) < (2 : ℚ) ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k))
  have he : k * (n + 2) < 2 ^ n := by
    have hs : n ^ 2 ≤ 2 ^ n := square_domination_aux k
    have ht : k * (n + 2) < n ^ 2 := by dsimp [n]; nlinarith only [Nat.zero_le k]
    exact ht.trans_le hs
  have hc := hbound n
  simp only [List.length_replicate, abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℚ) ≤ 2) _)] at hc
  have hstep : C ^ (n + 2) ≤ ((2 : ℚ) ^ k) ^ (n + 2) :=
    pow_le_pow_left₀ hCp (hk.trans hk2).le _
  rw [← pow_mul] at hstep
  exact (not_lt_of_ge (hc.trans hstep)) (pow_lt_pow_right₀ (by norm_num) he)

theorem strict_expressiveness (a : σ) :
    (∀ f : Series σ, rationalSeries f → finiteSeries f) ∧
    ∃ f : Series σ, finiteSeries f ∧ ¬ rationalSeries f := by
  refine ⟨rational_in_finite, ⟨fun w => (2 : ℚ) ^ (2 ^ w.length : ℕ), ?_,
    double_exp_not_rational a⟩⟩
  let A : Machine σ (Fin 1) := ⟨fun _ => 2, fun _ i => .prod (.var i) (.var i)⟩
  refine ⟨1, A, .var 0, fun w => ?_⟩
  rw [Machine.semantics_vector]
  change _ = A.vector w 0
  induction w with
  | nil => norm_num [A, Machine.vector]
  | cons b w ih =>
    have hh : A.vector (b :: w) 0 = A.vector w 0 ^ 2 := by
      change (Term.prod (.var (0 : Fin 1)) (.var 0)).eval (!w.isEmpty) (A.vector w) = _
      cases !w.isEmpty <;> simp [Term.eval, pow_two]
    rw [hh, ← ih]
    simp only [List.length_cons, ← pow_mul, pow_succ (2 : ℕ) w.length]

end NonSpecialProduct

import P.RealPlaceFactorEq_M33131
import P.ProdMemIdealPowSum_M65920
import P.WeightSingle_M81211

section

noncomputable section
namespace ExplicitBounds_1.ArithmeticGrowth
open scoped NNReal BigOperators
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open Ari_102.Pri_101 (BoundedLatticePairs subspace_distance_3)

section Degree
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ} {ω : L → ℝ} {x y : ℝ}
  {S S' S'' Z : Submodule K (Pol_101 K dep)}
theorem mem_filtration_of_le_2 (h : x ≤ y) : weight_filtration_1 p dep K ω x ≤ weight_filtration_1 p dep K ω y :=
  fun _ hQ => mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hQ a ha).trans h

theorem weight_filtration_mul_le_add : weight_filtration_1 p dep K ω x * weight_filtration_1 p dep K ω y ≤ weight_filtration_1 p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ h _ h' => mul_mem_weight_filtration_add_2 h h'

theorem pow_le_weight_filtration_1 (h : S ≤ weight_filtration_1 p dep K ω x) (b : ℕ) : S ^ b ≤ weight_filtration_1 p dep K ω (b * x) := by
  induction b with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using pow_mem_weight_filtration_4 (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0
  | succ b ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (mul_le_mul' ih h).trans weight_filtration_mul_le_add

theorem pow_le_weighted_submodule (h : S ≤ weighted_polynomial_submodule_1 p dep K ω x) (b : ℕ) : S ^ b ≤ weighted_polynomial_submodule_1 p dep K ω (b * x) := by
  induction b with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using pow_mem_weighted_submodule (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0
  | succ b ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (mul_le_mul' ih h).trans (Submodule.mul_le.2 fun _ h _ h' => mul_mem_weighted_submodule h h')

theorem weight_filtration_pow_mul_le (e f : ℕ) : (S * weight_filtration_1 p dep K ω x) ^ e * weight_filtration_1 p dep K ω y ^ f ≤
    S ^ e * weight_filtration_1 p dep K ω (e * x + f * y) := by
  rw [mul_pow, mul_assoc]
  exact mul_le_mul' le_rfl
    ((mul_le_mul' (pow_le_weight_filtration_1 le_rfl e) (pow_le_weight_filtration_1 le_rfl f)).trans weight_filtration_mul_le_add)

theorem mul_weight_filtration_le {E b c : ℕ} (h : S ≤ weight_filtration_1 p dep K ω y) (h' : S' ≤ weight_filtration_1 p dep K ω y)
    (h'' : S'' ≤ weight_filtration_1 p dep K ω y)
    (z₁ : S ^ E * weight_filtration_1 p dep K ω (E * x + (b + c : ℕ) * (y + x)) ≤ Z)
    (z₂ : S' ^ b * weight_filtration_1 p dep K ω (b * x + (E + c : ℕ) * (y + x)) ≤ Z)
    (z₃ : S'' ^ c * weight_filtration_1 p dep K ω (c * x + (E + b : ℕ) * (y + x)) ≤ Z) :
    ((S ⊔ S' ⊔ S'') * weight_filtration_1 p dep K ω x) ^ (E + b + c) ≤ Z := by
  have w : ∀ {T : Submodule K (Pol_101 K dep)}, T ≤ weight_filtration_1 p dep K ω y →
      T * weight_filtration_1 p dep K ω x ≤ weight_filtration_1 p dep K ω (y + x) :=
    fun hT => (mul_le_mul' hT le_rfl).trans weight_filtration_mul_le_add
  rw [Submodule.sup_mul, Submodule.sup_mul]
  refine (sup_pow_le_sup_mul (sup_le (w h) (w h')) (w h'') _ _).trans
    (sup_le ?_ ((weight_filtration_pow_mul_le _ _).trans z₃))
  refine (mul_le_mul' (sup_pow_le_sup_mul (w h) (w h') _ _) le_rfl).trans ?_
  rw [Submodule.sup_mul, mul_assoc, mul_assoc, ← pow_add, ← pow_add]
  exact sup_le ((weight_filtration_pow_mul_le _ _).trans z₁) ((weight_filtration_pow_mul_le _ _).trans z₂)

end Degree
section h_arg_1415
variable {ι κ φ : Type} {p : ℕ} [Fact p.Prime] {n k : ℕ}
  {r : WittCoordinateLift p κ (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ}
  {U : ℕ → φ → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n}
theorem null_succ_eq_sup (j : ℕ) :
    w_arith.null p _ n k r τ γ U (j + 1) = w_arith.null p _ n k r τ γ U j ⊔
    relation_filtration_submodule p n k r τ γ U j :=
  rfl

theorem tower_submodule_le_filtration (j : ℕ) : relation_filtration_submodule p n k r τ γ U j ≤ weight_filtration_1 p _ _ 1 k :=
  inf_le_left.trans inf_le_left

theorem null_submodule_le_weight_filtration (j : ℕ) : w_arith.null p _ n k r τ γ U j ≤ weight_filtration_1 p _ _ 1 k := by
  induction j with
  | zero => exact bot_le
  | succ j ih => exact (null_succ_eq_sup j).le.trans (sup_le ih (tower_submodule_le_filtration j))

theorem iterated_filtration_bound (m : ℕ → ℕ)
    {Z : Submodule (PrimeLocalAnalysis.padic_matrix_set_transform p) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n)} (i : ℕ) (y : ℝ)
    (h : ∀ j < i, relation_filtration_submodule p n k r τ γ U j ^ m j *
      weight_filtration_1 p _ _ 1 ((1 + ∑ a ∈ Finset.range i, m a : ℕ) * (k : ℝ) + y) ≤ Z) :
    w_arith.null p _ n k r τ γ U i ^ (1 + ∑ a ∈ Finset.range i, m a) * weight_filtration_1 p _ _ 1 y ≤ Z := by
  induction i generalizing y with
  | zero =>
    rw [Finset.sum_range_zero, add_zero, pow_one]
    exact (Submodule.bot_mul _).le.trans bot_le
  | succ i ih =>
    rw [Finset.sum_range_succ, ← add_assoc] at h ⊢
    rw [null_succ_eq_sup]
    refine (mul_le_mul' (sup_pow_le_sup_mul (null_submodule_le_weight_filtration i) (tower_submodule_le_filtration i) _ _) le_rfl).trans ?_
    rw [Submodule.sup_mul, mul_assoc, mul_assoc]
    have hk : ∀ (e : ℕ) (z : ℝ), weight_filtration_1 p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k ^ e *
        weight_filtration_1 p _ _ 1 z ≤ weight_filtration_1 p _ _ 1 (e * k + z) :=
      fun e z => (mul_le_mul' (pow_le_weight_filtration_1 le_rfl e) le_rfl).trans weight_filtration_mul_le_add
    refine sup_le ((mul_le_mul' le_rfl (hk _ _)).trans (ih _ fun j hj => ?_)) ?_
    · refine (mul_le_mul' le_rfl (mem_filtration_of_le_2 (le_of_eq ?_))).trans (h j (by omega))
      push_cast
      ring
    · refine (mul_le_mul' le_rfl ((hk _ _).trans (mem_filtration_of_le_2 ?_))).trans (h i (by omega))
      have : (0 : ℝ) ≤ m i * k := by positivity
      push_cast
      linarith

end h_arg_1415
section CMFieldProperties_1
variable {L V : Type} [DecidableEq L] (p : ℕ) [Fact p.Prime] (dep : L → ℕ) (N : ℝ)
    (y : V → L → ℤ)
def padic_polynomial_atlas_1 (w : BoundedLatticePairs (w_arith.SevenIndexConstraint L V)) : Submodule (PrimeLocalAnalysis.padic_matrix_set_transform p) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) dep) :=
  (w_arith.ConstantTuple_1.dual_lattice_submodule p dep N y w).map (uniform_projective_property p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N).subtype

variable {p dep N y}
theorem padic_transform_mem_1 {w : BoundedLatticePairs (w_arith.SevenIndexConstraint L V)} {Q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) dep} : Q ∈
    padic_polynomial_atlas_1 p dep N y w ↔
    ∃ h : Q ∈ uniform_projective_property p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N, (⟨Q, h⟩ : uniform_projective_property p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N) ∈
        w_arith.ConstantTuple_1.dual_lattice_submodule p dep N y w :=
  ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, hx⟩, fun ⟨h, hx⟩ => ⟨⟨Q, h⟩, hx, rfl⟩⟩

theorem submodule_inf_eq_sup (w w' : BoundedLatticePairs (w_arith.SevenIndexConstraint L V)) : padic_polynomial_atlas_1 p dep N y (w ⊓ w') =
    padic_polynomial_atlas_1 p dep N y w ⊔ padic_polynomial_atlas_1 p dep N y w' :=
  Submodule.map_sup _ _ _

theorem mem_submodule_fold_lattice_pairs {w : BoundedLatticePairs (w_arith.SevenIndexConstraint L V)} {l : List (BoundedLatticePairs (w_arith.SevenIndexConstraint L V))}
    {Q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) dep}
    (h : Q ∈ padic_polynomial_atlas_1 p dep N y w) (hl : ∀ x ∈ l, Q ∈ padic_polynomial_atlas_1 p dep N y x) : Q ∈
        padic_polynomial_atlas_1 p dep N y (.fold_lattice_pairs w l) := by
  induction l with
  | nil => exact h
  | cons x l ih =>
    obtain ⟨h₁, h₂⟩ := padic_transform_mem_1.1 (hl x List.mem_cons_self)
    obtain ⟨_, h₃⟩ := padic_transform_mem_1.1 (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
    exact padic_transform_mem_1.2 ⟨h₁, h₂, h₃⟩

end CMFieldProperties_1
end ExplicitBounds_1.ArithmeticGrowth

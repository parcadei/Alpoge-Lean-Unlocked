import P.ExistsUniformRelationBounds_M72764
import P.TangentMinorCrossIdentity_M54017
import P.WeightSingle_M81211

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.ConstantTuple_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open Ari_102.Pri_101 (BoundedLatticePairs subspace_distance_3)

namespace submodule_growth_condition

section PolynomialGrowthFiltration
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ} {ω : L → ℝ} {x y : ℝ}
  {S S' S'' Z : Submodule K (Pol_101 K dep)}

theorem wef_100 (h : x ≤ y) : weight_filtration_1 p dep K ω x ≤ weight_filtration_1 p dep K ω y :=
  fun _ hQ => mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hQ a ha).trans h
theorem weight_filtration_mul_le : weight_filtration_1 p dep K ω x * weight_filtration_1 p dep K ω y ≤ weight_filtration_1 p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ h _ h' => mul_mem_weight_filtration_add_2 h h'
theorem pow_le_weight_filtration (h : S ≤ weight_filtration_1 p dep K ω x) (b : ℕ) : S ^ b ≤ weight_filtration_1 p dep K ω (b * x) := by
  induction b with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using pow_mem_weight_filtration_4 (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0
  | succ b ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (mul_le_mul' ih h).trans weight_filtration_mul_le
theorem pow_le_weighted_submodule_1 (h : S ≤ weighted_polynomial_submodule_1 p dep K ω x) (b : ℕ) : S ^ b ≤ weighted_polynomial_submodule_1 p dep K ω (b * x) := by
  induction b with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using pow_mem_weighted_submodule (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0
  | succ b ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (mul_le_mul' ih h).trans (Submodule.mul_le.2 fun _ h _ h' => mul_mem_weighted_submodule h h')

theorem local_sq_error_cutoff_estimate (e f : ℕ) : (S * weight_filtration_1 p dep K ω x) ^ e * weight_filtration_1 p dep K ω y ^ f ≤ S ^ e * weight_filtration_1 p dep K ω (e * x + f * y) := by
  rw [mul_pow, mul_assoc]
  exact mul_le_mul' le_rfl ((mul_le_mul' (pow_le_weight_filtration le_rfl e) (pow_le_weight_filtration le_rfl f)).trans weight_filtration_mul_le)

theorem exists_dual_tangent_expansion {E b c : ℕ} (h : S ≤ weight_filtration_1 p dep K ω y) (h' : S' ≤ weight_filtration_1 p dep K ω y) (h'' : S'' ≤ weight_filtration_1 p dep K ω y)
    (z₁ : S ^ E * weight_filtration_1 p dep K ω (E * x + (b + c : ℕ) * (y + x)) ≤ Z)
    (z₂ : S' ^ b * weight_filtration_1 p dep K ω (b * x + (E + c : ℕ) * (y + x)) ≤ Z)
    (z₃ : S'' ^ c * weight_filtration_1 p dep K ω (c * x + (E + b : ℕ) * (y + x)) ≤ Z) :
    ((S ⊔ S' ⊔ S'') * weight_filtration_1 p dep K ω x) ^ (E + b + c) ≤ Z := by
  have w : ∀ {T : Submodule K (Pol_101 K dep)}, T ≤ weight_filtration_1 p dep K ω y → T * weight_filtration_1 p dep K ω x ≤ weight_filtration_1 p dep K ω (y + x) :=
    fun hT => (mul_le_mul' hT le_rfl).trans weight_filtration_mul_le
  rw [Submodule.sup_mul, Submodule.sup_mul]
  refine (sup_pow_add_le (sup_le (w h) (w h')) (w h'') _ _).trans (sup_le ?_ ((local_sq_error_cutoff_estimate _ _).trans z₃))
  refine (mul_le_mul' (sup_pow_add_le (w h) (w h') _ _) le_rfl).trans ?_
  rw [Submodule.sup_mul, mul_assoc, mul_assoc, ← pow_add, ← pow_add]
  exact sup_le ((local_sq_error_cutoff_estimate _ _).trans z₁) ((local_sq_error_cutoff_estimate _ _).trans z₂)
end PolynomialGrowthFiltration

section operator_compatibility
variable {ι κ φ : Type} {p : ℕ} [Fact p.Prime] {n k : ℕ}
  {r : WittCoordinateLift p κ (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ}
  {U : ℕ → φ → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n}

theorem null_succ_eq_sup (j : ℕ) : null p _ n k r τ γ U (j + 1) = null p _ n k r τ γ U j ⊔ witt_coordinate_submodule_1 p n k r τ γ U j := rfl
theorem witt_coordinates_le_weight_filtration (j : ℕ) : witt_coordinate_submodule_1 p n k r τ γ U j ≤ weight_filtration_1 p _ _ 1 k := inf_le_left.trans inf_le_left
theorem null_le_weight_filtration (j : ℕ) : null p _ n k r τ γ U j ≤ weight_filtration_1 p _ _ 1 k := by
  induction j with
  | zero => exact bot_le
  | succ j ih => rw [null_succ_eq_sup]; exact sup_le ih (witt_coordinates_le_weight_filtration j)

theorem iterated_product_mem_weight_filtration (m : ℕ → ℕ) {Z : Submodule (PrimeLocalAnalysis.padic_matrix_set_transform p) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n)} (i : ℕ) (y : ℝ)
    (h : ∀ j < i, witt_coordinate_submodule_1 p n k r τ γ U j ^ m j *
      weight_filtration_1 p _ _ 1 ((1 + ∑ a ∈ Finset.range i, m a : ℕ) * (k : ℝ) + y) ≤ Z) :
    null p _ n k r τ γ U i ^ (1 + ∑ a ∈ Finset.range i, m a) * weight_filtration_1 p _ _ 1 y ≤ Z := by
  induction i generalizing y with
  | zero =>
    rw [Finset.sum_range_zero, add_zero, pow_one]
    exact (Submodule.bot_mul _).le.trans bot_le
  | succ i ih =>
    rw [Finset.sum_range_succ, ← add_assoc] at h ⊢
    rw [null_succ_eq_sup]
    refine (mul_le_mul' (sup_pow_add_le (null_le_weight_filtration i) (witt_coordinates_le_weight_filtration i) _ _) le_rfl).trans ?_
    rw [Submodule.sup_mul, mul_assoc, mul_assoc]
    refine sup_le ?_ ?_
    · refine (mul_le_mul' le_rfl ((mul_le_mul' (pow_le_weight_filtration le_rfl _) le_rfl).trans weight_filtration_mul_le)).trans (ih _ fun j hj => ?_)
      refine le_trans (mul_le_mul' le_rfl (wef_100 (le_of_eq ?_))) (h j (by omega))
      push_cast
      ring
    · refine le_trans (mul_le_mul' le_rfl (((mul_le_mul' (pow_le_weight_filtration le_rfl _) le_rfl).trans weight_filtration_mul_le).trans
        (wef_100 ?_))) (h i (by omega))
      have : (0 : ℝ) ≤ m i * k := by positivity
      push_cast
      linarith
end operator_compatibility

section CMFieldProperties_1
variable {L V : Type} [Fintype L] [DecidableEq L] (p : ℕ) [Fact p.Prime] (dep : L → ℕ) (N : ℝ) (y : V → L → ℤ)

def weighted_polynomial_submodule_of_lattice_pairs (w : BoundedLatticePairs (SevenIndexConstraint L V)) : Submodule (PrimeLocalAnalysis.padic_matrix_set_transform p) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) dep) :=
  (dual_lattice_submodule p dep N y w).map (uniform_projective_property p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N).subtype
variable {p dep N y}
theorem mem_weighted_polynomial_submodule_iff {w : BoundedLatticePairs (SevenIndexConstraint L V)} {Q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) dep} : Q ∈ weighted_polynomial_submodule_of_lattice_pairs p dep N y w ↔
    ∃ h : Q ∈ uniform_projective_property p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N, (⟨Q, h⟩ : uniform_projective_property p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N) ∈ dual_lattice_submodule p dep N y w :=
  ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, hx⟩, fun ⟨h, hx⟩ => ⟨⟨Q, h⟩, hx, rfl⟩⟩
theorem weighted_submodule_sup (w w' : BoundedLatticePairs (SevenIndexConstraint L V)) : weighted_polynomial_submodule_of_lattice_pairs p dep N y (w ⊓ w') = weighted_polynomial_submodule_of_lattice_pairs p dep N y w ⊔ weighted_polynomial_submodule_of_lattice_pairs p dep N y w' :=
  Submodule.map_sup _ _ _
theorem mem_weighted_submodule_fold {w : BoundedLatticePairs (SevenIndexConstraint L V)} {l : List (BoundedLatticePairs (SevenIndexConstraint L V))} {Q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) dep}
    (h : Q ∈ weighted_polynomial_submodule_of_lattice_pairs p dep N y w) (hl : ∀ x ∈ l, Q ∈ weighted_polynomial_submodule_of_lattice_pairs p dep N y x) : Q ∈ weighted_polynomial_submodule_of_lattice_pairs p dep N y (.fold_lattice_pairs w l) := by
  induction l with
  | nil => exact h
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := mem_weighted_polynomial_submodule_iff.1 (hl x List.mem_cons_self)
    obtain ⟨h0, h3⟩ := mem_weighted_polynomial_submodule_iff.1 (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
    exact mem_weighted_polynomial_submodule_iff.2 ⟨h1, h2, h3⟩
end CMFieldProperties_1

section h_arg_11848
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem polynomial_arithmetic_growth {Q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n} {x : ℝ} :
    exists_map_of_aeval_eq_zero_iff (κ := κ) (φ := φ) (s := s) p n Q ∈ weight_filtration_1 p (summand_degree ι κ φ n s) _ 1 x ↔ Q ∈ weight_filtration_1 p _ _ 1 x := by
  classical
  have h : ∀ l : ι, (fun _ : ι => n) l = summand_degree ι κ φ n s (Sum.inl l) := fun _ => rfl
  refine ⟨fun hQ => mem_iff_support_weight_le.2 fun a ha => ?_, fun hQ => MultivariatePolynomials_1.rename_mem_weight_filtration h (ω := 1) hQ⟩
  have inj : Function.Injective (include_relation_term (ι := ι) (κ := κ) (φ := φ) (s := s) n) := fun v w e => by
    have e' := congrArg Subtype.val e
    have e1 : (Sum.inl v.1.1 : CompatibleLevelOperators ι κ φ s) = Sum.inl w.1.1 := congrArg Prod.fst e'
    have e2 : (include_relation_term (κ := κ) (φ := φ) (s := s) n v).1.2 = (include_relation_term (κ := κ) (φ := φ) (s := s) n w).1.2 :=
      congrArg Prod.snd e'
    exact Subtype.ext (Prod.ext (Sum.inl.inj e1) e2)
  have := mem_iff_support_weight_le.1 hQ (Finsupp.mapDomain (include_relation_term n) a) (by
    rw [exists_map_of_aeval_eq_zero_iff, support_rename_of_injective inj]
    exact Finset.mem_image_of_mem _ ha)
  exact (MultivariatePolynomials_1.weight_rename_of_proportional h 1 a).symm.trans_le this

theorem coefficient_valuation_antitone {i j : Fin s} (h : j ≤ i) (l : CompatibleLevelOperators ι κ φ s) : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (valuation_test_family κ j) l ≤ coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (valuation_test_family κ i) l := by
  have sub : l ∈ valuation_test_family (ι := ι) (φ := φ) κ j → l ∈ valuation_test_family (ι := ι) (φ := φ) κ i := by
    simp only [valuation_test_family, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases l with l | l | l | ⟨a, l⟩ | l
    exacts [id, id, id, fun h' => h'.trans h, id]
  unfold coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero
  split_ifs with h1 h2
  exacts [le_rfl, absurd (sub h1) h2, zero_le_one, le_rfl]

theorem lattice_pair_weight_bound {N : ℝ} {y : analytic_ideal_condition_1 ι s (derivation_pairing ι n s k) → CompatibleLevelOperators ι κ φ s → ℤ} (x : PairedCoordinateIndices ι φ s k) (j : Fin s) {i : ℕ}
    (h : (j : ℕ) < i) : weighted_polynomial_submodule_of_lattice_pairs p (summand_degree ι κ φ n s) N y (coordinate_lattice_pair κ n x j) ≤ weighted_polynomial_submodule_of_lattice_pairs p (summand_degree ι κ φ n s) N y (iterated_lattice_inf κ n x i) := by
  induction i, h using Nat.le_induction with
  | base =>
    rw [iterated_lattice_inf, dif_pos j.2, weighted_submodule_sup]
    exact le_sup_right
  | succ i _ ih =>
    rw [iterated_lattice_inf]
    split_ifs
    · rw [weighted_submodule_sup]
      exact le_sup_of_le_left ih
    · exact ih
end h_arg_11848

end submodule_growth_condition
end w_arith.ConstantTuple_1

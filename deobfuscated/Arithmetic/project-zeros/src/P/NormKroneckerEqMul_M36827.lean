module

public import P.SpanInsertOnePowMono_M36982
public import P.FlatConditionTranspose_M10269

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal
noncomputable section
namespace Ari_102.FiniteConfigurations.MatrixSpans
open int_102.Sub

variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype κ] in
private theorem matrix_action_apply_mem {M : int_102.{0} ℚ} {X : M.Sub Unit} {x : μ → M.W} (hx : x ∈ (pow μ X).1)
    (p : Matrix κ μ ℚ) (k : κ) : (fun _ => arithmeticAction_1 _ p x k) ∈ X.1 :=
  le_iff_pointwise.1 ((map_pow_le_pow_1 (Matrix.of fun (_ : Unit) m => p k m) X).trans (pow_unit_1 X).le)
    (variable_pow_eq_sum_iff_map.2 ⟨x, hx, funext fun _ => by simp [binary_map_apply_eq_sum]⟩)

private theorem pow_le_rank_sup {M : int_102.{0} ℚ} (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit)
    (X : M.Sub Unit) : pow μ X ≤ exists_complementary_rank_minor p fun k => K k ⊔ X :=
  le_iff_pointwise.2 fun _ hx => mem_swapped_product_iff.2 fun k => le_iff_pointwise.1 le_sup_right (matrix_action_apply_mem hx p k)

section weight_sequence_bounds
variable {M : CompleteStrictRank.{0} ℚ} {A B : M.toint_102.Sub Unit} (W : SubobjectIntervalQuotient M A B) (hBA : B ≤ A)
include hBA

theorem read_mass_eq_relative_value {S : M.toint_102.Sub μ} (hB : pow μ B ≤ S) (hA : S ≤ pow μ A) :
    Fin_101.eta_100 (W.read μ S) = (M.rel S (pow μ B)).toReal := by
  rw [Fin_101.eta_100, ← W.read_pow_eq_bot μ, W.rel_read_eq μ _ _ hB hA le_rfl (int_102.Sub.span_insert_one_pow_mono hBA)]

theorem read_join_power (q : Matrix μ ι ℚ) {U : ι → M.toint_102.Sub Unit} (hU : ∀ i, U i ≤ A) :
    W.read μ (exists_independent_test_columns q U ⊔ pow μ B) = exists_independent_test_columns q fun i => W.read Unit (U i ⊔ B) := by
  classical
  have hV i : U i ⊔ B ≤ A := sup_le (hU i) hBA
  have hc (i : ι) : homogeneous_gradient_estimate (fun m => q m i) (U i ⊔ B) ⊔ pow μ B ≤ pow μ A :=
    sup_le ((gradient_le_pow _ _).trans (int_102.Sub.span_insert_one_pow_mono (hV i))) (int_102.Sub.span_insert_one_pow_mono hBA)
  have key (s : Finset ι) :
      W.read μ ((s.sup fun i => homogeneous_gradient_estimate (fun m => q m i) (U i ⊔ B)) ⊔ pow μ B) =
      s.sup fun i => homogeneous_gradient_estimate (fun m => q m i) (W.read Unit (U i ⊔ B)) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sup_empty, bot_sup_eq]; exact W.read_pow_eq_bot μ
    | insert j s _ ih =>
      rw [Finset.sup_insert, Finset.sup_insert, sup_sup_distrib_right, W.subobject_pair_condition μ _ _ le_sup_right
        (hc j) le_sup_right (sup_le (Finset.sup_le fun i _ => le_sup_left.trans (hc i))
        (int_102.Sub.span_insert_one_pow_mono hBA)), ih]
      exact congrArg (· ⊔ _) (W.matrix_image_condition _ (U j ⊔ B) ((pow_unit_1 B).trans_le le_sup_right)
        ((hV j).trans_eq (pow_unit_1 A).symm))
  refine Eq.trans (congrArg _ (le_antisymm (sup_le_sup_right (test_columns_le fun i => ?_) _)
    (sup_le (test_columns_le fun i => ?_) le_sup_right))) (key univ)
  · exact (gradient_estimate_mono _ le_sup_left).trans (column_image_le_matrix_image q (fun i => U i ⊔ B) i)
  · rw [gradient_preserves_join]
    exact sup_le ((column_image_le_matrix_image q U i).trans le_sup_left) ((gradient_le_pow _ _).trans le_sup_right)

theorem read_complementary_minor (p : Matrix κ μ ℚ) {K : κ → M.toint_102.Sub Unit} (hB : ∀ k, B ≤ K k)
    (hA : ∀ k, K k ≤ A) : W.read μ (pow μ A ⊓ exists_complementary_rank_minor p K) = exists_complementary_rank_minor p fun k => W.read Unit (K k) := by
  classical
  have h_loc_20854 := int_102.Sub.span_insert_one_pow_mono (ι := μ) hBA
  have hr k : pow μ B ≤ (K k).exi_108 fun _ m => p k m :=
    map_le_iff_le_comap_1.1 ((map_pow_le_pow_1 _ B).trans ((pow_unit_1 B).trans_le (hB k)))
  suffices ∀ s : Finset κ, W.read μ (pow μ A ⊓ s.inf fun k => (K k).exi_108 fun _ m => p k m) =
      s.inf fun k => (W.read Unit (K k)).exi_108 fun _ m => p k m from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.inf_empty, inf_top_eq]; exact W.read_pow_eq_top μ
  | insert j s _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert, inf_inf_distrib_left, W.read_inf μ _ _
      (le_inf h_loc_20854 (hr j)) inf_le_left (le_inf h_loc_20854 (Finset.le_inf fun k _ => hr k)) inf_le_left,
      ih, W.matrix_map_of_pow_le (fun _ m => p j m) (K j) ((pow_unit_1 B).trans_le (hB j))
        ((hA j).trans_eq (pow_unit_1 A).symm)]
end weight_sequence_bounds

def norm_kronecker_eq_mul {C ι : Type} (h : ℝ) (a : ι → C) : ι → Tag C := fun i => ⟨a i, h⟩

section h_arg_11907
variable {C R : Type} {r : FinitelyGeneratedRelAlgClosedBase C R} (ρ : MonotoneSubspacePair r) {c₀ : C} {r₀ : R}

theorem regular_function_pair_refl (u : C) : r.regular_function_pair_condition u u := fun _ _ _ _ => le_rfl
theorem regular_parameter_refl (τ : R) : r.regular_parameter_condition τ τ := fun _ _ _ _ => le_rfl

theorem relative_filtration_eq_weight [DecidableEq μ] (a : ι → Tag C) (k₀ : Tag R) (q : Matrix μ ι ℚ) :
    ρ.M.rel (exists_independent_test_columns q (ρ.U ∘ a)) (pow μ (ρ.K k₀)) = r.N (fun _ => k₀) a q := by
  have h := ρ.rel_eq a (fun _ : μ => k₀) 1 q
  rw [Matrix.one_mul] at h
  rw [← identity_minor_eq_power]
  exact h

theorem coordinate_le_high (a : ι → Tag C) (i : ι) : ρ.U (a i) ≤ ρ.high a :=
  Finset.le_sup (f := ρ.U ∘ a) (mem_univ i)

theorem mul_lower_le_error (b : κ → Tag R) (k : κ) : ρ.low b ≤ ρ.K (b k) :=
  Finset.inf_le (f := ρ.K ∘ b) (mem_univ k)

theorem tagged_subspace_le_sup {u : C} (h : r.regular_function_pair_condition u c₀) (c : ℝ) (k₀ : Tag R) :
    ρ.U ⟨u, c⟩ ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K k₀ :=
  (ρ.regular_upper_le_sup h c fun _ : Unit => k₀).trans (sup_le_sup_left (mul_lower_le_error ρ _ ()) _)

theorem constant_action_mem_high (a : ι → Tag C) (q : Matrix μ ι ℚ) (p : Matrix κ μ ℚ) (k : κ) {x}
    (hx : x ∈ (exists_independent_test_columns q (ρ.U ∘ a)).1) : (fun _ => arithmeticAction_1 _ p x k) ∈ (ρ.high a).1 :=
  matrix_action_apply_mem (le_iff_pointwise.1 (test_columns_le_pow q (coordinate_le_high ρ a)) hx) p k

variable {a : ι → C} {b : κ → R} (ha : ∀ i, r.regular_function_pair_condition (a i) c₀) (hb : ∀ k, r.regular_parameter_condition (b k) r₀)
  (q : Matrix μ ι ℚ) (p : Matrix κ μ ℚ)

include hb in
theorem power_le_complementary_minor :
    exists_independent_test_columns q (ρ.U ∘ norm_kronecker_eq_mul 0 a) ⊓ pow μ (ρ.K ⟨r₀, 0⟩) ≤ exists_complementary_rank_minor p (ρ.K ∘ norm_kronecker_eq_mul 0 b) :=
  le_iff_pointwise.2 fun _ hx => mem_swapped_product_iff.2 fun k => le_iff_pointwise.1 (ρ.inf_high_le_regular_kernel (hb k) 0 (norm_kronecker_eq_mul 0 a))
    ⟨matrix_action_apply_mem hx.2 p k, constant_action_mem_high ρ _ q p k hx.1⟩

include hb in
theorem normalized_coordinate_value_1 [DecidableEq μ] :
    r.N (norm_kronecker_eq_mul 0 b) (norm_kronecker_eq_mul 0 a) (p * q) +
      ρ.M.rel (exists_independent_test_columns q (ρ.U ∘ norm_kronecker_eq_mul 0 a) ⊓ exists_complementary_rank_minor p (ρ.K ∘ norm_kronecker_eq_mul 0 b)) (pow μ (ρ.K ⟨r₀, 0⟩)) =
      r.N (norm_kronecker_eq_mul 0 fun _ => r₀) (norm_kronecker_eq_mul 0 a) q := by
  have h := ρ.M.rel_add (le_inf inf_le_left (power_le_complementary_minor ρ (a := a) hb q p)) inf_le_left
  rw [ρ.M.rel_inf_right, ρ.M.rel_inf_right, relative_filtration_eq_weight ρ, ρ.rel_eq,
    ρ.M.rel_eq_of_inf_eq (B' := pow μ (ρ.K ⟨r₀, 0⟩)) (inf_congr_left
    (inf_le_inf_right _ inf_le_left) (inf_le_right.trans inf_le_right))] at h
  exact h.symm

include ha hb in
theorem complementary_minor_join_power :
    (exists_independent_test_columns q (ρ.U ∘ norm_kronecker_eq_mul 0 a) ⊔ pow μ (ρ.K ⟨r₀, 0⟩)) ⊓
        exists_complementary_rank_minor p (fun k => ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨b k, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) =
      exists_independent_test_columns q (ρ.U ∘ norm_kronecker_eq_mul 0 a) ⊓ exists_complementary_rank_minor p (ρ.K ∘ norm_kronecker_eq_mul 0 b) ⊔ pow μ (ρ.K ⟨r₀, 0⟩) := by
  rw [sup_comm, sup_inf_assoc_of_le _ (pow_le_rank_sup p _ _), sup_comm]
  congr 1
  refine le_antisymm (le_inf inf_le_left (le_iff_pointwise.2 fun x hx => mem_swapped_product_iff.2 fun k => ?_))
    (le_inf inf_le_left (le_iff_pointwise.2 fun x hx => mem_swapped_product_iff.2 fun k => ?_))
  · let a' : Option ι → Tag C := fun o => o.elim ⟨c₀, 0⟩ (norm_kronecker_eq_mul 0 a)
    have hk := mem_swapped_product_iff.1 hx.2 k
    rw [val_sup_1] at hk
    obtain ⟨u, hu, z, hz, e⟩ := Submodule.mem_sup.1 hk
    have hz' : z ∈ (ρ.high a').1 := by
      rw [← add_sub_cancel_left u z, e]
      exact sub_mem (le_iff_pointwise.1 (Finset.sup_le fun i _ => coordinate_le_high ρ a' (some i) :
        ρ.high (norm_kronecker_eq_mul 0 a) ≤ _) (constant_action_mem_high ρ _ q p k hx.1)) (le_iff_pointwise.1 (coordinate_le_high ρ a' none) hu.1)
    rw [← e]
    exact add_mem hu.2 (le_iff_pointwise.1 (ρ.inf_high_le_regular_kernel (hb k) 0 a') ⟨hz, hz'⟩)
  · let b' : Bool → Tag R := fun t => cond t ⟨b k, 0⟩ ⟨r₀, 0⟩
    have hy := le_iff_pointwise.1 (Finset.sup_le fun i _ => ρ.regular_upper_le_sup (ha i) 0 b' :
      ρ.high (norm_kronecker_eq_mul 0 a) ≤ _) (constant_action_mem_high ρ _ q p k hx.1)
    rw [val_sup_1] at hy
    obtain ⟨u, hu, z, hz, e⟩ := Submodule.mem_sup.1 hy
    rw [val_sup_1, ← e]
    refine Submodule.add_mem_sup ⟨hu, ?_⟩ (le_iff_pointwise.1 (mul_lower_le_error ρ b' false) hz)
    rw [← add_sub_cancel_right u z, e]
    exact sub_mem (mem_swapped_product_iff.1 hx.2 k) (le_iff_pointwise.1 (mul_lower_le_error ρ b' true) hz)

abbrev NumberFieldApproximationData (c₀ : C) (r₀ : R) := SubobjectIntervalQuotient ρ.M (ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩)

variable {ρ} (W : NumberFieldApproximationData ρ c₀ r₀)

def prime_degree_bounds_map_cast_int_matrix (u : C) : W.N.Sub Unit := W.read Unit (ρ.U ⟨u, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩)
def local_bound_matrix_image (τ : R) : W.N.Sub Unit := W.read Unit (ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩)

theorem auxiliary_space_eq_top : prime_degree_bounds_map_cast_int_matrix W c₀ = ⊤ := by rw [prime_degree_bounds_map_cast_int_matrix, ← W.read_pow_eq_top Unit, pow_unit_1]

theorem local_matrix_image_eq_bot : local_bound_matrix_image W r₀ = ⊥ := by
  rw [local_bound_matrix_image, sup_eq_right.2 (inf_le_right (a := ρ.U ⟨c₀, 0⟩)), ← W.read_pow_eq_bot Unit, pow_unit_1]

include ha hb in
theorem finite_rank_ratio_bound :
    Fin_101.eta_100 (M := W.N) (exists_independent_test_columns q (fun i => prime_degree_bounds_map_cast_int_matrix W (a i)) ⊓ exists_complementary_rank_minor p fun k => local_bound_matrix_image W (b k)) =
      r.N (norm_kronecker_eq_mul 0 fun _ => r₀) (norm_kronecker_eq_mul 0 a) q - r.N (norm_kronecker_eq_mul 0 b) (norm_kronecker_eq_mul 0 a) (p * q) := by
  classical
  have hU i : (ρ.U ∘ norm_kronecker_eq_mul 0 a) i ≤ ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ := tagged_subspace_le_sup ρ (ha i) 0 _
  have hP := int_102.Sub.span_insert_one_pow_mono (ι := μ) (le_sup_right : ρ.K ⟨r₀, 0⟩ ≤ ρ.U ⟨c₀, 0⟩ ⊔ _)
  have hC := sup_le (test_columns_le_pow q hU) hP
  have e := normalized_coordinate_value_1 ρ (a := a) hb q p
  have eva_108 := ne_top_of_le_ne_top ENNReal.coe_ne_top (le_add_self.trans_eq e)
  rw [show (exists_independent_test_columns q fun i => prime_degree_bounds_map_cast_int_matrix W (a i)) = _ from (read_join_power W le_sup_right q hU).symm,
    show (exists_complementary_rank_minor p fun k => local_bound_matrix_image W (b k)) = _ from (read_complementary_minor W le_sup_right p (K := fun k =>
      ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨b k, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (fun _ => le_sup_right)
      fun _ => sup_le_sup_right inf_le_left _).symm,
    ← W.read_inf μ _ _ le_sup_right hC (le_inf hP (pow_le_rank_sup p _ _)) inf_le_left, ← inf_assoc,
    inf_eq_left.2 hC, complementary_minor_join_power ρ ha hb q p,
    read_mass_eq_relative_value W le_sup_right le_sup_right (sup_le (inf_le_left.trans (test_columns_le_pow q hU)) hP),
    ρ.M.rel_sup_right_1]
  have h := congrArg ENNReal.toReal e
  rw [ENNReal.toReal_add ENNReal.coe_ne_top eva_108, ENNReal.coe_toReal, ENNReal.coe_toReal] at h
  linarith

include ha in
theorem bounded_multiplier_of_rational_matrix :
    Fin_101.eta_100 (M := W.N) (exists_independent_test_columns q fun i => prime_degree_bounds_map_cast_int_matrix W (a i)) = r.N (norm_kronecker_eq_mul 0 fun _ => r₀) (norm_kronecker_eq_mul 0 a) q := by
  have h := finite_rank_ratio_bound (b := Empty.elim) (hb := fun k => k.elim) (p := 0) (W := W) ha q
  rwa [complementary_minor_eq_top_of_empty, inf_top_eq, Matrix.zero_mul, r.zero, NNReal.coe_zero, sub_zero] at h

include hb in
theorem matrix_image_measure_bound [DecidableEq μ] : Fin_101.eta_100 (M := W.N) (exists_complementary_rank_minor p fun k => local_bound_matrix_image W (b k)) =
    r.N (norm_kronecker_eq_mul 0 fun _ => r₀) (norm_kronecker_eq_mul 0 fun _ => c₀) (1 : Matrix μ μ ℚ) -
      r.N (norm_kronecker_eq_mul 0 b) (norm_kronecker_eq_mul 0 fun _ => c₀) p := by
  have h := finite_rank_ratio_bound (a := fun _ : μ => c₀) (ha := fun _ => regular_function_pair_refl c₀) (hb := hb)
    (q := 1) (p := p) (W := W)
  rwa [auxiliary_space_eq_top, identity_matrix_constructions_eq, identity_minor_eq_power, MatrixSpans.mul_pow_factorization, top_inf_eq, Matrix.mul_one] at h
end h_arg_11907

end Ari_102.FiniteConfigurations.MatrixSpans

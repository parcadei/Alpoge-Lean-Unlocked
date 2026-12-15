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

section weight_sequence_bounds
variable {M : CompleteStrictRank.{0} ℚ} {A B : M.toint_102.Sub Unit} (W : SubobjectIntervalQuotient M A B) (hBA : B ≤ A)
include hBA

theorem read_mass_eq_relative_value {S : M.toint_102.Sub μ} (hB : pow μ B ≤ S) (hA : S ≤ pow μ A) :
    Fin_101.eta_100 (W.read μ S) = (M.rel S (pow μ B)).toReal := by
  rw [Fin_101.eta_100, ← W.read_pow_eq_bot, W.rel_read_eq μ S _ hB hA le_rfl (span_insert_one_pow_mono hBA)]

theorem read_sup_pow (v : μ → ℚ) {U : M.toint_102.Sub Unit} (hU : U ≤ A) :
    W.read μ (homogeneous_gradient_estimate v U ⊔ pow μ B) = homogeneous_gradient_estimate v (W.read Unit (U ⊔ B)) := by
  have h := W.matrix_image_condition (fun i (_ : Unit) => v i) (U ⊔ B) ((pow_unit_1 B).le.trans le_sup_right)
    ((sup_le hU hBA).trans (pow_unit_1 A).ge)
  have e : homogeneous_gradient_estimate v (U ⊔ B) ⊔ pow μ B = homogeneous_gradient_estimate v U ⊔ pow μ B := by
    rw [gradient_preserves_join, sup_assoc, sup_eq_right.2 (gradient_le_pow v B)]
  exact (congrArg _ e.symm).trans h

theorem read_join_power (q : Matrix μ ι ℚ) {U : ι → M.toint_102.Sub Unit} (hU : ∀ i, U i ≤ A) :
    W.read μ (exists_independent_test_columns q U ⊔ pow μ B) = exists_independent_test_columns q fun i => W.read Unit (U i ⊔ B) := by
  classical
  have hle : ∀ i, homogeneous_gradient_estimate (fun m => q m i) (U i) ≤ pow μ A := fun i => (gradient_le_pow _ _).trans (span_insert_one_pow_mono (hU i))
  unfold exists_independent_test_columns
  induction (univ : Finset ι) using Finset.induction_on with
  | empty => simpa using W.read_pow_eq_bot μ
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sup_insert, sup_sup_distrib_right, W.subobject_pair_condition μ _ _ le_sup_right
      (sup_le (hle i) (span_insert_one_pow_mono hBA)) le_sup_right (sup_le (Finset.sup_le fun j _ => hle j) (span_insert_one_pow_mono hBA)), ih,
      read_sup_pow W hBA _ (hU i)]

theorem read_complementary_minor (p : Matrix κ μ ℚ) {K : κ → M.toint_102.Sub Unit} (hB : ∀ k, B ≤ K k) (hA : ∀ k, K k ≤ A) :
    W.read μ (pow μ A ⊓ exists_complementary_rank_minor p K) = exists_complementary_rank_minor p fun k => W.read Unit (K k) := by
  classical
  have hle : ∀ k, pow μ B ≤ (K k).exi_108 fun _ m => p k m := fun k =>
    map_le_iff_le_comap_1.1 ((map_pow_le_pow_1 _ B).trans ((pow_unit_1 B).le.trans (hB k)))
  unfold exists_complementary_rank_minor
  induction (univ : Finset κ) using Finset.induction_on with
  | empty => simpa using W.read_pow_eq_top μ
  | insert k s hk ih =>
    rw [Finset.inf_insert, Finset.inf_insert, inf_inf_distrib_left, W.read_inf μ _ _
      (le_inf (span_insert_one_pow_mono hBA) (hle k)) inf_le_left (le_inf (span_insert_one_pow_mono hBA) (Finset.le_inf fun j _ => hle j))
      inf_le_left, ih]
    exact congrArg (· ⊓ _) (W.matrix_map_of_pow_le _ _ ((pow_unit_1 B).le.trans (hB k)) ((hA k).trans (pow_unit_1 A).ge))
end weight_sequence_bounds

def norm_kronecker_eq_mul {C ι : Type} (h : ℝ) (a : ι → C) : ι → Tag C := fun i => ⟨a i, h⟩

section h_arg_11907
variable {C R : Type} {r : FinitelyGeneratedRelAlgClosedBase C R} (ρ : MonotoneSubspacePair r) {c₀ : C} {r₀ : R}

theorem regular_function_pair_refl (u : C) : r.regular_function_pair_condition u u := fun _ _ _ _ => le_rfl
theorem regular_parameter_refl (τ : R) : r.regular_parameter_condition τ τ := fun _ _ _ _ => le_rfl

theorem relative_filtration_eq_weight [DecidableEq μ] (a : ι → Tag C) (k₀ : Tag R) (q : Matrix μ ι ℚ) :
    ρ.M.rel (exists_independent_test_columns q (ρ.U ∘ a)) (pow μ (ρ.K k₀)) = r.N (fun _ => k₀) a q := by
  have h := ρ.rel_eq a (fun _ : μ => k₀) 1 q
  rwa [Matrix.one_mul, show ρ.K ∘ (fun _ : μ => k₀) = fun _ => ρ.K k₀ from rfl, identity_minor_eq_power] at h

theorem coordinate_le_high (a : ι → Tag C) (i : ι) : ρ.U (a i) ≤ ρ.high a := Finset.le_sup (f := ρ.U ∘ a) (mem_univ i)

theorem mul_lower_le_error (b : κ → Tag R) (k : κ) : ρ.low b ≤ ρ.K (b k) := Finset.inf_le (f := ρ.K ∘ b) (mem_univ k)

theorem tagged_subspace_le_sup {u : C} (h : r.regular_function_pair_condition u c₀) (c : ℝ) (k₀ : Tag R) : ρ.U ⟨u, c⟩ ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K k₀ :=
  (ρ.regular_upper_le_sup h c fun _ : Unit => k₀).trans (sup_le_sup_left (mul_lower_le_error ρ (fun _ : Unit => k₀) ()) _)

theorem constant_action_mem_high (a : ι → Tag C) (q : Matrix μ ι ℚ) (p : Matrix κ μ ℚ) (k : κ) {x}
    (hx : x ∈ (exists_independent_test_columns q (ρ.U ∘ a)).1) : (fun _ => arithmeticAction_1 _ p x k) ∈ (ρ.high a).1 :=
  aeval_mem_submodule_pow.1 (map_pow_le_pow_1 p _ ⟨x, test_columns_le_pow q (coordinate_le_high ρ a) hx, rfl⟩) k

variable {a : ι → C} {b : κ → R} (ha : ∀ i, r.regular_function_pair_condition (a i) c₀) (hb : ∀ k, r.regular_parameter_condition (b k) r₀)
  (q : Matrix μ ι ℚ) (p : Matrix κ μ ℚ)

include hb in
theorem power_le_complementary_minor :
    exists_independent_test_columns q (ρ.U ∘ norm_kronecker_eq_mul 0 a) ⊓ pow μ (ρ.K ⟨r₀, 0⟩) ≤ exists_complementary_rank_minor p (ρ.K ∘ norm_kronecker_eq_mul 0 b) := fun x hx =>
  mem_swapped_product_iff.2 fun k => ρ.inf_high_le_regular_kernel (hb k) 0 (norm_kronecker_eq_mul 0 a)
    ⟨aeval_mem_submodule_pow.1 (map_pow_le_pow_1 p _ ⟨x, hx.2, rfl⟩) k, constant_action_mem_high ρ _ q p k hx.1⟩

include hb in
theorem normalized_coordinate_value_1 [DecidableEq μ] :
    r.N (norm_kronecker_eq_mul 0 b) (norm_kronecker_eq_mul 0 a) (p * q) +
      ρ.M.rel (exists_independent_test_columns q (ρ.U ∘ norm_kronecker_eq_mul 0 a) ⊓ exists_complementary_rank_minor p (ρ.K ∘ norm_kronecker_eq_mul 0 b)) (pow μ (ρ.K ⟨r₀, 0⟩)) =
      r.N (norm_kronecker_eq_mul 0 fun _ => r₀) (norm_kronecker_eq_mul 0 a) q := by
  have h₀ := power_le_complementary_minor ρ (a := a) hb q p
  rw [← ρ.rel_eq, show norm_kronecker_eq_mul 0 (fun _ : μ => r₀) = fun _ => ⟨r₀, 0⟩ from rfl, ← relative_filtration_eq_weight ρ,
    ← ρ.M.rel_inf_right (exists_independent_test_columns q _) (pow μ _), ρ.M.rel_add (le_inf inf_le_left h₀) inf_le_left, ρ.M.rel_inf_right]
  congr 1
  refine ρ.M.rel_eq_of_inf_eq (le_antisymm ?_ (inf_le_inf_left _ inf_le_right))
  exact le_inf inf_le_left (le_inf (inf_le_left.trans inf_le_left) inf_le_right)

include ha hb in
theorem complementary_minor_join_power :
    (exists_independent_test_columns q (ρ.U ∘ norm_kronecker_eq_mul 0 a) ⊔ pow μ (ρ.K ⟨r₀, 0⟩)) ⊓ exists_complementary_rank_minor p (fun k => ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨b k, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) =
      exists_independent_test_columns q (ρ.U ∘ norm_kronecker_eq_mul 0 a) ⊓ exists_complementary_rank_minor p (ρ.K ∘ norm_kronecker_eq_mul 0 b) ⊔ pow μ (ρ.K ⟨r₀, 0⟩) := by
  have hK : pow μ (ρ.K ⟨r₀, 0⟩) ≤ exists_complementary_rank_minor p fun k => ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨b k, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ := fun x hx =>
    mem_swapped_product_iff.2 fun k => (le_sup_right : ρ.K ⟨r₀, 0⟩ ≤ _) (aeval_mem_submodule_pow.1 (map_pow_le_pow_1 p _ ⟨x, hx, rfl⟩) k)
  rw [sup_comm, sup_inf_assoc_of_le _ hK, sup_comm]
  congr 1
  refine ext_apply_of_mem fun x => and_congr_right fun hx => mem_swapped_product_iff.trans (Iff.trans (forall_congr' fun k => ?_) mem_swapped_product_iff.symm)
  have hy := constant_action_mem_high ρ _ q p k hx
  revert hy
  generalize (fun _ : Unit => arithmeticAction_1 _ p x k) = y
  intro hy
  constructor
  · intro h
    obtain ⟨u, hu, z, hz, rfl⟩ := mem_adjoin_inv_iff_mul_pow_mem.1 h
    refine (ρ.K ⟨b k, 0⟩).1.add_mem hu.2
      (ρ.inf_high_le_regular_kernel (hb k) 0 (fun o : Option ι => o.elim ⟨c₀, 0⟩ (norm_kronecker_eq_mul 0 a)) ⟨hz, ?_⟩)
    have h₁ : ρ.high (norm_kronecker_eq_mul 0 a) ≤ ρ.high fun o : Option ι => o.elim ⟨c₀, 0⟩ (norm_kronecker_eq_mul 0 a) :=
      Finset.sup_le fun i _ => coordinate_le_high ρ (fun o : Option ι => o.elim ⟨c₀, 0⟩ (norm_kronecker_eq_mul 0 a)) (some i)
    have h₂ := coordinate_le_high ρ (fun o : Option ι => o.elim ⟨c₀, 0⟩ (norm_kronecker_eq_mul 0 a)) none hu.1
    simpa using Submodule.sub_mem _ (h₁ hy) h₂
  · intro h
    let β : Bool → Tag R := fun o => if o then ⟨r₀, 0⟩ else ⟨b k, 0⟩
    have h₁ : ρ.high (norm_kronecker_eq_mul 0 a) ≤ ρ.U ⟨c₀, 0⟩ ⊔ ρ.low β := Finset.sup_le fun i _ => ρ.regular_upper_le_sup (ha i) 0 β
    obtain ⟨u, hu, z, hz, rfl⟩ := mem_adjoin_inv_iff_mul_pow_mem.1 (h₁ hy)
    refine mem_adjoin_inv_iff_mul_pow_mem.2 ⟨u, ⟨hu, ?_⟩, z, mul_lower_le_error ρ β true hz, rfl⟩
    simpa using Submodule.sub_mem (ρ.K ⟨b k, 0⟩).1 h (mul_lower_le_error ρ β false hz)

abbrev NumberFieldApproximationData (c₀ : C) (r₀ : R) := SubobjectIntervalQuotient ρ.M (ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩)

variable {ρ} (W : NumberFieldApproximationData ρ c₀ r₀)

def prime_degree_bounds_map_cast_int_matrix (u : C) : W.N.Sub Unit := W.read Unit (ρ.U ⟨u, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩)
def local_bound_matrix_image (τ : R) : W.N.Sub Unit := W.read Unit (ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩)

theorem auxiliary_space_eq_top : prime_degree_bounds_map_cast_int_matrix W c₀ = ⊤ := by rw [prime_degree_bounds_map_cast_int_matrix, ← W.read_pow_eq_top Unit, pow_unit_1]

theorem local_matrix_image_eq_bot : local_bound_matrix_image W r₀ = ⊥ := 
  (congrArg _ ((sup_eq_right.2 inf_le_right).trans (pow_unit_1 _).symm)).trans (W.read_pow_eq_bot Unit)

include ha hb in
theorem finite_rank_ratio_bound :
    Fin_101.eta_100 (M := W.N) (exists_independent_test_columns q (fun i => prime_degree_bounds_map_cast_int_matrix W (a i)) ⊓ exists_complementary_rank_minor p fun k => local_bound_matrix_image W (b k)) =
      r.N (norm_kronecker_eq_mul 0 fun _ => r₀) (norm_kronecker_eq_mul 0 a) q - r.N (norm_kronecker_eq_mul 0 b) (norm_kronecker_eq_mul 0 a) (p * q) := by
  classical
  have hU : ∀ i, (ρ.U ∘ norm_kronecker_eq_mul 0 a) i ≤ ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ := fun i => tagged_subspace_le_sup ρ (ha i) 0 _
  have hX := sup_le (test_columns_le_pow q hU) (span_insert_one_pow_mono le_sup_right)
  have hK : pow μ (ρ.K ⟨r₀, 0⟩) ≤ exists_complementary_rank_minor p fun k => ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨b k, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ := fun x hx =>
    mem_swapped_product_iff.2 fun k => (le_sup_right : ρ.K ⟨r₀, 0⟩ ≤ _) (aeval_mem_submodule_pow.1 (map_pow_le_pow_1 p _ ⟨x, hx, rfl⟩) k)
  have h₁ := read_join_power W le_sup_right q hU
  have h₂ := read_complementary_minor W le_sup_right p (K := fun k => ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨b k, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩)
    (fun _ => le_sup_right) fun _ => sup_le_sup_right inf_le_left _
  have h₃ := normalized_coordinate_value_1 ρ (a := a) hb q p
  unfold prime_degree_bounds_map_cast_int_matrix local_bound_matrix_image
  erw [← h₁]
  rw [← h₂, ← W.read_inf μ _ _ le_sup_right hX (le_inf (span_insert_one_pow_mono le_sup_right) hK) inf_le_left, ← inf_assoc,
    inf_eq_left.2 hX, complementary_minor_join_power ρ ha hb, read_mass_eq_relative_value W le_sup_right le_sup_right
      ((sup_le_sup_right inf_le_left _).trans hX), ρ.M.rel_sup_right_1, eq_sub_iff_add_eq']
  have hfin := (ENNReal.add_ne_top.1 (h₃.trans_ne ENNReal.coe_ne_top)).2
  rw [← ENNReal.coe_toReal, ← ENNReal.coe_toReal, ← h₃, ENNReal.toReal_add ENNReal.coe_ne_top hfin]

include ha in
theorem bounded_multiplier_of_rational_matrix : Fin_101.eta_100 (M := W.N) (exists_independent_test_columns q fun i => prime_degree_bounds_map_cast_int_matrix W (a i)) = r.N (norm_kronecker_eq_mul 0 fun _ => r₀) (norm_kronecker_eq_mul 0 a) q := by
  have h := finite_rank_ratio_bound (b := (Empty.elim : Empty → R)) ha (fun k => k.elim) q 0 W
  rwa [complementary_minor_eq_top_of_empty, inf_top_eq, Matrix.zero_mul, r.zero, NNReal.coe_zero, sub_zero] at h

include hb in
theorem matrix_image_measure_bound [DecidableEq μ] : Fin_101.eta_100 (M := W.N) (exists_complementary_rank_minor p fun k => local_bound_matrix_image W (b k)) =
    r.N (norm_kronecker_eq_mul 0 fun _ => r₀) (norm_kronecker_eq_mul 0 fun _ => c₀) (1 : Matrix μ μ ℚ) - r.N (norm_kronecker_eq_mul 0 b) (norm_kronecker_eq_mul 0 fun _ => c₀) p := by
  have h := finite_rank_ratio_bound (a := fun _ : μ => c₀) (fun _ => regular_function_pair_refl c₀) hb 1 p W
  rwa [auxiliary_space_eq_top, identity_matrix_constructions_eq, identity_minor_eq_power, mul_pow_factorization, top_inf_eq, Matrix.mul_one] at h
end h_arg_11907

end Ari_102.FiniteConfigurations.MatrixSpans

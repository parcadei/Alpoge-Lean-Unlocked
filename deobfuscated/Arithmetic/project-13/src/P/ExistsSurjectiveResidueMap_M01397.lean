import P.ExistsTranslateDistSq_M62620
import P.AssemblePadicTermsAppend_M84916
import P.ExistsIndepUniformSplit_M33169
import P.BoundedRatioOfSubspaceCondition_M65132

noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.discriminant_error_bound
open Ari_102 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations)

namespace prime_residue_constraint
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem lie_equations_evaluation (g : fib_100 p m) (v : prime_residue_space_3 p) :
    fiber_action g v = Finsupp.linearCombination (witt_vector_ring p) (fun l => assemble_polynomial_family (g.1 (lie_preservation_equations l))) v :=
  (Finsupp.linearCombination_apply _ _).symm

theorem fiber_action_eq_zero_of_support_vanishing (g : fib_100 p m) (v : prime_residue_space_3 p) (i : ℕ)
    (h : ∀ l, v l ≠ 0 → g.1 (lie_preservation_equations l) i = 0) : fiber_action g v i = 0 := by
  unfold fiber_action
  rw [Finsupp.sum_apply]
  refine Finset.sum_eq_zero fun l hl => ?_
  simp [assemble_polynomial_family, h l (Finsupp.mem_support_iff.1 hl)]

omit [Fact p.Prime] in
theorem zero_coordinate_of_mem_hyperplane {a : weighted_polynomial_submodule_of_lattice_pairs p m} (ha : a ∈ Pri_101.hyp (1 : fib_100 p m) 0) : a 0 = 0 := by
  have hle : Pri_101.hyp (1 : fib_100 p m) 0 ≤ LinearMap.ker (Finsupp.lapply 0) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, hk, rfl⟩
    change (Finsupp.single k (1 : ZMod (p ^ (m + 1)))) 0 = 0
    rw [Finsupp.single_apply]
    exact ite_eq_right_iff.2 fun h => absurd h (Set.mem_compl_singleton_iff.1 hk)
  simpa using hle ha

def prime_power_residue_hom_1 (p m : ℕ) [Fact p.Prime] : ZMod (p ^ (m + 1)) →+* padic_matrix_set_transform p :=
  ZMod.castHom (dvd_pow_self p m.succ_ne_zero) (padic_matrix_set_transform p)

def exists_surjective_residue_map_1 : prime_residue_space_3 p →+ (ℕ →₀ padic_matrix_set_transform p) :=
  Finsupp.mapRange.addMonoidHom (WittVector.constantCoeff (p := p) (R := padic_matrix_set_transform p)).toAddMonoidHom

def reduce (g : fib_100 p m) : (ℕ →₀ padic_matrix_set_transform p) →ₗ[padic_matrix_set_transform p] (ℕ →₀ padic_matrix_set_transform p) :=
  Finsupp.linearCombination (padic_matrix_set_transform p) fun l => (g.1 (lie_preservation_equations l)).mapRange (prime_power_residue_hom_1 p m) (map_zero _)

theorem witt_constant_coeff_cast_val (x : ZMod (p ^ (m + 1))) :
    WittVector.constantCoeff ((x.val : witt_vector_ring p)) = prime_power_residue_hom_1 p m x := by
  rw [map_natCast, prime_power_residue_hom_1, ZMod.castHom_apply, ZMod.natCast_val]

theorem residue_smul_assemble_eq_constant_coeff_smul (x : witt_vector_ring p) (a : weighted_polynomial_submodule_of_lattice_pairs p m) :
    exists_surjective_residue_map_1 (x • assemble_polynomial_family a) = WittVector.constantCoeff x • a.mapRange (prime_power_residue_hom_1 p m)
        (map_zero _) := by
  ext i
  show WittVector.constantCoeff (x * ((a i).val : witt_vector_ring p)) =
      WittVector.constantCoeff x * prime_power_residue_hom_1 p m (a i)
  rw [map_mul, witt_constant_coeff_cast_val]

theorem residue_factor_equivariant (g : fib_100 p m) (v : prime_residue_space_3 p) : exists_surjective_residue_map_1 (fiber_action g v) =
    reduce g (exists_surjective_residue_map_1 v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp [lie_equations_evaluation]
  | add v w wed_100 hw =>
    rw [lie_equations_evaluation, map_add, ← lie_equations_evaluation,
      ← lie_equations_evaluation, map_add, wed_100, hw, map_add, map_add]
  | single l x =>
    rw [fiber_action, Finsupp.sum_single_index (by rw [zero_smul]), residue_smul_assemble_eq_constant_coeff_smul]
    simp [exists_surjective_residue_map_1, reduce, Finsupp.linearCombination_single]

theorem residue_map_equivariant (g : fib_100 p m) (a : weighted_polynomial_submodule_of_lattice_pairs p m) :
    reduce g (a.mapRange (prime_power_residue_hom_1 p m) (map_zero _)) =
        (g.1 a).mapRange (prime_power_residue_hom_1 p m) (map_zero _) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [Finsupp.mapRange_add (map_add _), map_add, ha, hb]
  | single l r =>
    have h_loc_6107 : (Finsupp.single l r : weighted_polynomial_submodule_of_lattice_pairs p m) = r • lie_preservation_equations l := by simp
    rw [Finsupp.mapRange_single, reduce, Finsupp.linearCombination_single, h_loc_6107, map_smul]
    ext i
    simp

theorem reduce_injective (g : fib_100 p m) : Function.Injective (reduce g) := by
  have hinv : (reduce g⁻¹).comp (reduce g) = LinearMap.id := by
    refine Finsupp.lhom_ext fun l b => ?_
    have hlo_120 : (g⁻¹).1 (g.1 (lie_preservation_equations l)) = lie_preservation_equations l := by
      rw [← LinearEquiv.mul_apply, ← Subgroup.coe_mul, inv_mul_cancel]
      rfl
    have h_loc_6107 : reduce g (Finsupp.single l b) =
        b • (g.1 (lie_preservation_equations l)).mapRange (prime_power_residue_hom_1 p m) (map_zero _) :=
      Finsupp.linearCombination_single _ _ _
    rw [LinearMap.comp_apply, h_loc_6107, map_smul, residue_map_equivariant, hlo_120, Finsupp.mapRange_single,
        map_one, Finsupp.smul_single_one, LinearMap.id_apply]
  exact Function.LeftInverse.injective (g := reduce g⁻¹) fun w => LinearMap.congr_fun hinv w

theorem witt_is_unit_iff_constant_coeff_ne_zero (x : witt_vector_ring p) : IsUnit x ↔ WittVector.constantCoeff x ≠ 0 :=
  ⟨fun h => (h.map _).ne_zero, fun h => WittVector.isUnit_of_coeff_zero_ne_zero x
      (by simpa using h)⟩

theorem admissible_fiber_action (g : fib_100 p m) {v : prime_residue_space_3 p} (wed_100 : v.admissible_residue) :
    (fiber_action g v).admissible_residue := by
  obtain ⟨l, hl⟩ := wed_100
  have eva_108 : exists_surjective_residue_map_1 v ≠ 0 := fun h =>
    (witt_is_unit_iff_constant_coeff_ne_zero _).1 hl (by simpa [exists_surjective_residue_map_1] using DFunLike.congr_fun h l)
  have hne' : exists_surjective_residue_map_1 (fiber_action g v) ≠ 0 := by
    rw [residue_factor_equivariant]
    exact fun h => eva_108 (reduce_injective g (h.trans (map_zero _).symm))
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hne'
  exact ⟨i, (witt_is_unit_iff_constant_coeff_ne_zero _).2 (by simpa [exists_surjective_residue_map_1] using hi)⟩

end prime_residue_constraint

open prime_residue_constraint in
theorem prime_residue_constraint_holds : prime_residue_constraint := by
  intro p _ m g v i height_cons_one_le_sum _ h_cont_63 wed_100
  refine ⟨fiber_action_eq_zero_of_support_vanishing g v 0 fun l hl => ?_, admissible_fiber_action g wed_100,
    fiber_action_eq_zero_of_support_vanishing g v i, fun c => ?_⟩
  · have hlo_200 : l ≠ 0 := by
      rintro rfl
      exact hl height_cons_one_le_sum
    have hmem : lie_preservation_equations l ∈ Pri_101.hyp (1 : fib_100 p m) 0 := Submodule.subset_span ⟨l, hlo_200, rfl⟩
    refine zero_coordinate_of_mem_hyperplane ?_
    rw [← h_cont_63]
    exact Submodule.mem_map_of_mem hmem
  · simp only [lie_equations_evaluation, map_smul]

end w_arith.AllDegreesForm_1.ExactFibreBounds.discriminant_error_bound

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.discriminant_error_bound
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

namespace weighted_chart_condition
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {U : Set ℝ}
  {lam : ℝ≥0}

theorem affine_relation_coordinate_bound (ok : AffineRelationSystem p (recursive_weight_bound U) lam) {m : ℕ} (ι : ℕ ↪ ℕ) (i : ℕ) {k : ℕ} (hk : k ≤ m + 1) :
    S.blo_106 (recursive_weight_bound U) lam ι (homogeneous_gluing_base_change (lie_preservation_equations i : weighted_polynomial_submodule_of_lattice_pairs p m) k) = S.G (recursive_weight_bound U) (m + 1) k (exists_valuation_comparison_family ι (lie_preservation_equations i : weighted_polynomial_submodule_of_lattice_pairs p m)) := by
  rw [S.submodule_constructions_eq_of_fg (homogeneous_base_change_fg _ k), S.gluing_component_eq_comparison ok.pf weighted_integer_admissible hk]

theorem lie_equations_base_change (ok : AffineRelationSystem p (recursive_weight_bound U) lam) {m : ℕ} (ι : ℕ ↪ ℕ) (i : ℕ) {k : ℕ} (hk : k ≤ m + 1) :
    PrimeLocalAnalysis.supported_on_variables {signed_matrix_term p m ι i} (S.blo_106 (recursive_weight_bound U) lam ι (homogeneous_gluing_base_change (lie_preservation_equations i : weighted_polynomial_submodule_of_lattice_pairs p m) k)) := by
  rw [affine_relation_coordinate_bound S ok ι i hk]
  exact ((S.equivariant_filtration_of_le ok.pf hk).eqv.exists_base_coordinates_of_galois_stable_line lie_equations_uniformization).supported_on_of_depends_on (depends_on_of_index_mem (Finset.mem_singleton_self _))

end weighted_chart_condition

theorem weighted_chart_criterion : weighted_chart_condition := by
  intro p _ _ W _ D S U lam m _ _ ok ι i k hk
  refine ⟨weighted_chart_condition.lie_equations_base_change S ok ι i hk, ?_⟩
  rw [map_aeval_eq_zero_of_ker_le, ← gluing_at_succ]
  exact weighted_chart_condition.lie_equations_base_change S ok ι i le_rfl

end w_arith.AllDegreesForm_1.ExactFibreBounds.discriminant_error_bound

end

end

noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.discriminant_error_bound
open Ari_102 Ari_102.Pri_101 w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.ExactFibreBounds
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs lie_preservation_equations)

namespace residue_fiber_error_reduction

theorem lie_equations_single {p m : ℕ} (k : ℕ) (a : ZMod (p ^ (m + 1))) :
    (Finsupp.single k a : weighted_polynomial_submodule_of_lattice_pairs p m) = a • lie_preservation_equations k := by
  simp [lie_preservation_equations, Finsupp.smul_single]

end residue_fiber_error_reduction

open prime_list_of_finset residue_fiber_error_reduction in
theorem residue_fiber_error_bound : residue_fiber_error_reduction := by
  intro hD p _ m w
  choose t ht using fun l => hD p (m + 1) (w l)
  refine ⟨w.support.toList.flatMap fun l => weighted_polynomial_pairs_1 l (t l) (m + 1), ?_, ?_⟩
  · intro x hx
    simp only [List.mem_flatMap, Finset.mem_toList, Finsupp.mem_support_iff, weighted_polynomial_pairs_1,
        List.mem_map,
      List.mem_range] at hx
    obtain ⟨l, hl, c, -, rfl⟩ := hx
    exact ⟨l, hl, c, lie_equations_single l _⟩
  · intro l
    rw [assemble_padic_terms_flat_map, Finset.sum_map_toList w.support fun i =>
        assemble_padic_terms (weighted_polynomial_pairs_1 (m := m) i (t i) (m + 1))]
    simp only [assemble_weighted_pairs_of_le_succ _ _ _ le_rfl, Finsupp.finsetSum_apply, Finsupp.single_apply,
      Finset.sum_ite_eq']
    split_ifs with h
    · rw [← neg_sub]; exact (dvd_neg).2 (ht l)
    · simp [Finsupp.notMem_support_iff.1 h]

end w_arith.AllDegreesForm_1.ExactFibreBounds.discriminant_error_bound

end

section

open Filter
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.discriminant_error_bound
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

namespace prime_residue_relation_1

open prime_residue_condition_58

theorem torsion_action_estimate {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} (h : configuration_permutation_subgroup) {x y : W.M.F} {c : ℝ}
    (hn : SquareCornerBounds x y c) : SquareCornerBounds (h • x) (h • y) c :=
  (square_corner_bounds_map_iff (W.ratio_multiplier_eq h)).2 hn

theorem hyperplane_stabilizer_constraint {p : ℕ} [Fact p.Prime] {m : ℕ} {ι : ℕ ↪ ℕ} {h : configuration_permutation_subgroup} {g : fib_100 p m} {i k c : ℕ}
    {w : prime_residue_space_3 p}
    (hw0 : w 0 = 0) (hwi : w i = 0) (hk : w k ≠ 0) (hH : aeval_preserves_congruence g (hyp 1 0) = hyp 1 0)
    (hgi : g.1 (lie_preservation_equations k) i = 0)
    (h_loc_4643 : prime_power_lift_condition_reindex h (exists_valuation_comparison_family ι (lie_preservation_equations k : weighted_polynomial_submodule_of_lattice_pairs p m)) = exists_valuation_comparison_family ι (g.1 (lie_preservation_equations k))) :
    let a : weighted_polynomial_submodule_of_lattice_pairs p m := (p : ZMod (p ^ (m + 1))) ^ c • lie_preservation_equations k
    a 0 = 0 ∧ a i = 0 ∧ g.1 a 0 = 0 ∧ g.1 a i = 0 ∧ prime_power_lift_condition_reindex h (exists_valuation_comparison_family ι a) = exists_valuation_comparison_family ι (g.1 a) := by
  intro a
  have matrix_comparison_of_local_data : k ≠ 0 := fun e => hk (e ▸ hw0)
  have hki : k ≠ i := fun e => hk (e ▸ hwi)
  have off : ∀ j, j ≠ k → a j = 0 := fun j hj => by
    simp [a, Ne.symm hj]
  refine ⟨off 0 (Ne.symm matrix_comparison_of_local_data), off i (Ne.symm hki), ?_, ?_, ?_⟩
  · exact preserves_zero_coordinate hH (off 0 (Ne.symm matrix_comparison_of_local_data))
  · simp only [a, map_smul, Finsupp.smul_apply, hgi, _root_.smul_zero]
  · simp only [a, map_smul, exists_valuation_comparison_family, PrimeLocalAnalysis.gram_form_smul]
    funext ω
    have e := congrFun h_loc_4643 ω
    simp only [prime_power_lift_condition_reindex, Function.comp_apply, exists_valuation_comparison_family] at e ⊢
    rw [e]

end prime_residue_relation_1

open prime_residue_relation_1 prime_residue_condition_58 in
theorem prime_residue_relation_holds : prime_residue_relation_1 := by
  intro lim differential_membership_iff h_arg_7974 hz h_arg_10872 p _ _ W _ D S U lam m hU hI ok ι Ω κ X φ hφ link O h g s i w hs mul_vec_mem_kernel
      hw0 hwi hg0 hH
    h_cont_63 h_loc_8305 hfix
  obtain ⟨u, hu, huw⟩ := differential_membership_iff p m w
  have derivation_minor_term : ∀ l ∈ u, l.1 0 = 0 ∧ l.1 i = 0 ∧ g.1 l.1 0 = 0 ∧ g.1 l.1 i = 0 ∧
      prime_power_lift_condition_reindex h (exists_valuation_comparison_family ι l.1) = exists_valuation_comparison_family ι (g.1 l.1) := fun l hl => by
    obtain ⟨k, hk, c, hc⟩ := hu l hl
    rw [hc]
    exact hyperplane_stabilizer_constraint hw0 hwi hk hH (h_cont_63 k hk).1 (h_cont_63 k hk).2
  set u' := u.map fun l => (g.1 l.1, l.2)
  have h_ne_zero_415 : ∀ l ∈ u', l.1 0 = 0 := fun l hl => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hl
    exact (derivation_minor_term y hy).2.2.1
  have hc' : (assemble_padic_terms u').SubmodulePreorder (m + 1) (fiber_action g w) :=
    submodule_preorder_trans (inverse_perm_agrees (assemble_padic_terms_equivariant g u)) (fiber_action_monotone g huw)
  have step : ∀ E, h • induced_element_map hφ (X.a s • X.exists_uniform_valuation_bound_of_is_algebraic E (transform_weighted_pairs E u)) =
      induced_element_map hφ (X.a s • X.exists_uniform_valuation_bound_of_is_algebraic E (transform_weighted_pairs E u')) :=
    fun E => by
      have e := h_arg_7974 hz h_arg_10872 p W D S U lam m hU hI ok ι Ω κ X φ hφ link h g s i E
          (transform_weighted_pairs E u) hs mul_vec_mem_kernel
        (fun l hl => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hl
          exact derivation_minor_term y hy) h_loc_8305 hfix
      rw [e]
      simp [u', transform_weighted_pairs, List.map_map, Function.comp_def]
  obtain ⟨c₁, h₁⟩ := O.word u w (fun l hl => (derivation_minor_term l hl).1) huw
  obtain ⟨c₂, h₂⟩ := O.word u' (fiber_action g w) h_ne_zero_415 hc'
  have t₁ : filtration_converges_at_prime p (fun E => induced_element_map hφ (X.a s • X.exists_uniform_valuation_bound_of_is_algebraic E (transform_weighted_pairs E u')))
      (h • induced_element_map hφ (X.a s • O.pt w)) :=
    ⟨c₁, h₁.mono fun E hE => by
      dsimp only at hE ⊢
      rw [← step E]
      exact torsion_action_estimate h ((square_corner_bounds_map_iff hφ).2 (hE.smul _))⟩
  have t₂ : filtration_converges_at_prime p (fun E => induced_element_map hφ (X.a s • X.exists_uniform_valuation_bound_of_is_algebraic E (transform_weighted_pairs E u')))
      (induced_element_map hφ (X.a s • O.pt (fiber_action g w))) :=
    ⟨c₂, h₂.mono fun E hE => (square_corner_bounds_map_iff hφ).2 (hE.smul _)⟩
  exact (lim p W.M _).2.1 _ _ t₁ t₂

end w_arith.AllDegreesForm_1.ExactFibreBounds.discriminant_error_bound

end

end

section

open scoped NNReal
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.discriminant_error_bound
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

namespace prime_residue_compatibility
open PrimeLocalAnalysis
variable {K : Type} [Field K] {W : NormalizedMeasureAction K} [W.IsDense]

private theorem compatible_on_indexed_subobject {I : Finset prime_measure_index} {x x' : W.M.F} (h : Mri_100.compatible_ring_filtrations x x') (hx : supported_on_variables I x)
    (hx' : supported_on_variables I x') {U : W.M.Sub Unit} (hU : U ∈ indexed_subobject_set W I) : Mri_100.filtration_pair_compatible_1 x x' U := by
  obtain ⟨I', hd, hU⟩ := hU
  have indep : ∀ {y : W.M.F}, supported_on_variables I y → ∀ a, Fin_101.eta_100 (U ⊓ y.step a) =
      Fin_101.eta_100 U * Fin_101.eta_100 (y.step a) := fun hy a => by
    have := bounded_ratio_of_subspace_condition hU (hy.exists_common_exceptional_integer hd.symm a)
    rwa [int_102.Sub.pow_unit_1, inf_comm, mul_comm] at this
  rw [Mri_100.filtration_pair_compatible_1, filtration_intersection_factorization (indep hx), filtration_intersection_factorization (indep hx'), h.mul_volume_ball_le_lintegral_of_circle_average]
  ring

private theorem filtration_pair_compatible_of_finite {I : Finset prime_measure_index} {x x' : W.M.F} (h : Mri_100.compatible_ring_filtrations x x') (hx : supported_on_variables I x)
    (hx' : supported_on_variables I x') {S : W.M.Sub Unit} (hS : finite_prime_integrability_condition W I S) : Mri_100.filtration_pair_compatible_1 x x' S := by
  have shift : ∀ {U : W.M.Sub Unit},
      Mri_100.filtration_pair_compatible_1 x x' U ↔ Mri_100.filtration_pair_compatible_1 (x.represents_ultralimit_scalar_action (-x.mul_volume_ball_le_lintegral_of_circle_average)) (x'.represents_ultralimit_scalar_action (-(-x.mul_volume_ball_le_lintegral_of_circle_average))) U :=
          fun {U} => by
    rw [Mri_100.filtration_pair_compatible_1, Mri_100.filtration_pair_compatible_1, Mri_100.pairing_translate_right, Mri_100.pairing_translate_right]
    constructor <;> intro e <;> linarith
  have mass : paired_integrals_eq_diagonal (W.M.Sub Unit) = 1 := W.mass
  refine shift.2 (Fin_101.filtration_pair_of_subspace_divisor (h.represents_ultralimit_scalar_action _) ?_
      (fun U hU => shift.1 (compatible_on_indexed_subobject h hx hx' hU)) hS)
  rw [Mri_100.first_moment_translate, mass]
  ring

end prime_residue_compatibility

theorem prime_residue_compatibility_holds : prime_residue_compatibility := by
  intro p _ _ W _ D S U lam m _ _ ok ι Ω κ X φ hφ hζ i y n hy up exi_145
  refine hy W.M φ hφ n fun N hN => ?_
  rw [hζ N hN.weighted_bound_of_irreducibility]
  obtain ⟨d, on⟩ := S.exists_support_omit_coordinate ok hN
  exact fun t => prime_residue_compatibility.filtration_pair_compatible_of_finite n.adj_100 up exi_145 (on.exists_common_exceptional_integer disjoint_signed_term_omit t)

end w_arith.AllDegreesForm_1.ExactFibreBounds.discriminant_error_bound

end

end

noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.discriminant_error_bound
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (prime_measure_space_2)

theorem prime_residue_action_preserves_weight_condition : configuration_action_preservation := by
  intro p _ _ W h
  refine ⟨fun x y => NormalizedMeasureAction.action_map_add _ h x y, fun n x hu hd hx => ?_⟩
  have local_derivation_defect_le := Fin_101.map_weighted_matrix_condition _ (W.ratio_multiplier_eq h Unit) n.adj_100 hx
  change Mri_100.weighted_witt_matrix_condition (h • n.up) (h • n.exi_145) (h • x) at local_derivation_defect_le
  rwa [hu, hd] at local_derivation_defect_le

end w_arith.AllDegreesForm_1.ExactFibreBounds.discriminant_error_bound

end

noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.discriminant_error_bound
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily)

namespace prime_residue_bound

theorem eq_of_square_corner_bounds {L : Type} [CompleteValuedLattice L] {x y : Mri_100 L} (h : SquareCornerBounds x y 0) : x = y := by
  ext a
  have h₁ := h.1 a
  have h₂ := h.2 a
  rw [sub_zero] at h₁ h₂
  exact le_antisymm h₁ h₂

end prime_residue_bound

theorem prime_residue_bound_holds_1 : prime_residue_bound := by
  intro p _ _ W _ D S U lam m _ _ ok ι i k x y hk the_104 h
  obtain ⟨o₁, sum_eq_zero_1, -, h_loc_3098, h_arg_2449⟩ := S.exists_compatible_filtration_pair (ι := ι) ok i (le_refl (m + 1))
  obtain ⟨o₂, pair_compatible, -, h_loc_11235, -⟩ := S.exists_compatible_filtration_pair (ι := ι) ok i hk
  have line : ∀ j ≤ m + 1, S.blo_106 (recursive_weight_bound U) lam ι (homogeneous_gluing_base_change (lie_preservation_equations i : weighted_polynomial_submodule_of_lattice_pairs p m) j) =
      S.G (recursive_weight_bound U) (m + 1) j (exists_valuation_comparison_family ι (lie_preservation_equations i : weighted_polynomial_submodule_of_lattice_pairs p m)) :=
    fun j hj => (S.submodule_constructions_eq_of_fg (homogeneous_base_change_fg _ _)).trans (S.gluing_component_eq_comparison ok.pf weighted_integer_admissible hj)
  have h_le_3056 : ∀ j ≤ m + 1, PrimeLocalAnalysis.supported_on_variables {signed_matrix_term p m ι i}
      (S.G (recursive_weight_bound U) (m + 1) j (exists_valuation_comparison_family ι (lie_preservation_equations i : weighted_polynomial_submodule_of_lattice_pairs p m))) := by
    intro j hj
    have := ((S.equivariant_filtration_of_le ok.pf hj).eqv.exists_base_coordinates_of_galois_stable_line (lie_equations_uniformization (ι := ι) (l := i))).on lie_equations_valuation_comparison.ge
    simpa [PrimeLocalAnalysis.FilteredNilpotentGenerators.power_series_evaluation_condition, PrimeLocalAnalysis.FilteredNilpotentGenerators.extract_weighted_indices] using this
  have top : S.blo_106 (recursive_weight_bound U) lam ι (map_aeval_eq_zero_of_ker_le (lie_preservation_equations i : weighted_polynomial_submodule_of_lattice_pairs p m)) =
      S.G (recursive_weight_bound U) (m + 1) (m + 1) (exists_valuation_comparison_family ι (lie_preservation_equations i : weighted_polynomial_submodule_of_lattice_pairs p m)) :=
    (congrArg _ (gluing_at_succ _).symm).trans (line _ le_rfl)
  rw [top, line k hk] at h
  let n₁ : Sig_100 W.M := ⟨_, o₁, sum_eq_zero_1⟩
  let n₂ : Sig_100 W.M := ⟨_, o₂, pair_compatible⟩
  obtain ⟨x₁, y₁⟩ := the_104 n₁ (h_le_3056 _ le_rfl) h_loc_3098
  obtain ⟨x₂, y₂⟩ := the_104 n₂ (h_le_3056 _ hk) h_loc_11235
  have base : SquareCornerBounds (x ⊞₂ S.G (recursive_weight_bound U) (m + 1) k (exists_valuation_comparison_family ι (lie_preservation_equations i : weighted_polynomial_submodule_of_lattice_pairs p m)) ⊞₂ S.G (recursive_weight_bound U) (m + 1) (m + 1)
      (exists_valuation_comparison_family ι (lie_preservation_equations i)))
      (y ⊞₂ S.G (recursive_weight_bound U) (m + 1) k (exists_valuation_comparison_family ι (lie_preservation_equations i : weighted_polynomial_submodule_of_lattice_pairs p m)) ⊞₂ S.G (recursive_weight_bound U) (m + 1) (m + 1)
          (exists_valuation_comparison_family ι (lie_preservation_equations i))) 0 := by
    rw [h]
    exact SquareCornerBounds.exists_root_reflection_matrix _ le_rfl
  have singleton_le_lift_box := SquareCornerBounds.presentation_support_restriction sum_eq_zero_1 (sum_eq_zero_1.weighted_matrix_condition_add_2 x₁ (h_arg_2449 k hk))
      (sum_eq_zero_1.weighted_matrix_condition_add_2 y₁ (h_arg_2449 k hk)) base
  exact prime_residue_bound.eq_of_square_corner_bounds (singleton_le_lift_box.presentation_support_restriction pair_compatible x₂ y₂)

end w_arith.AllDegreesForm_1.ExactFibreBounds.discriminant_error_bound

end

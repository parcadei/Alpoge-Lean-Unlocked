import P.ContainsSpecialLinear_M70313
import P.CommuteOrBoundedCommonMultiple_M03498

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

open Module IntermediateFieldIndependence_2 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem differentiability_criterion_3 : continuous_derivative_of_germ_embedding := by
  intro hO h_loc_10636 h_loc_11122 h_loc_16811 L Ω K _ _ _ _ _ t x ht hx B hB W _ _ _ G A w w' M₁ M₂ N₁ N₂ h1 h2 h3 h4
  have := hx.closed
  obtain ⟨⟨o, h_loc_11950⟩, ⟨o', h_loc_24133⟩⟩ := hO 2
  obtain ⟨f1, h_arg_13192, h_arg_14587⟩ := Submodule.exists_le_ker_of_notMem h2.1
  obtain ⟨pair_eq_code_of_equality, h_arg_12877, h_arg_9007⟩ := Submodule.exists_le_ker_of_notMem h1.1
  have h_mem_101 : ∀ a ∈ A, f1 a = 0 := fun a ha => h_arg_14587 (Submodule.mem_sup_left ha)
  have h_loc_23249 : f1 w = 0 := h_arg_14587 (Submodule.mem_sup_right (Submodule.mem_span_singleton_self w))
  have h_mem_845 : ∀ a ∈ A, pair_eq_code_of_equality a = 0 := fun a ha => h_arg_9007 ha
  let g1 : W →ₗ[K] K := (f1 w')⁻¹ • f1
  let symmetric_shear_conjugation : W →ₗ[K] K := (pair_eq_code_of_equality w)⁻¹ • pair_eq_code_of_equality - ((pair_eq_code_of_equality w)⁻¹ * pair_eq_code_of_equality w') • g1
  have hg1 : ∀ v, g1 v = (f1 w')⁻¹ * f1 v := fun v => rfl
  have hg0 : ∀ v, symmetric_shear_conjugation v = (pair_eq_code_of_equality w)⁻¹ * pair_eq_code_of_equality v - ((pair_eq_code_of_equality w)⁻¹ * pair_eq_code_of_equality w') * g1 v := fun v => rfl
  have h_mem_1529 : ∀ a ∈ A, g1 a = 0 := fun a ha => by rw [hg1, h_mem_101 a ha, mul_zero]
  have h_mem_1383 : ∀ a ∈ A, symmetric_shear_conjugation a = 0 := fun a ha => by rw [hg0, h_mem_845 a ha, h_mem_1529 a ha]; ring
  have h_loc_4932 : g1 w = 0 := by rw [hg1, h_loc_23249, mul_zero]
  have h_loc_24289 : g1 w' = 1 := by rw [hg1, inv_mul_cancel₀ h_arg_13192]
  have h_loc_22498 : symmetric_shear_conjugation w = 1 := by rw [hg0, h_loc_4932, inv_mul_cancel₀ h_arg_12877]; ring
  have h_loc_21519 : symmetric_shear_conjugation w' = 0 := by rw [hg0, h_loc_24289]; ring
  let π : W →ₗ[K] (Fin 2 → K) := LinearMap.pi ![symmetric_shear_conjugation, g1]
  let e := Pi.basisFun K (Fin 2)
  have h_loc_7372 : ∀ a ∈ A, π a = 0 := fun a ha => by
    funext i; fin_cases i <;> simp [π, h_mem_1383 a ha, h_mem_1529 a ha]
  have h_loc_19231 : π w = e 0 := by funext i; fin_cases i <;> simp [π, e, h_loc_22498, h_loc_4932]
  have h_loc_14968 : π w' = e 1 := by funext i; fin_cases i <;> simp [π, e, h_loc_21519, h_loc_24289]
  have h_mem_2018 : A.map π = ⊥ := (Submodule.eq_bot_iff _).mpr fun _ ⟨a, ha, h⟩ => h ▸ h_loc_7372 a ha
  have h_loc_24834 : (A ⊔ K ∙ w).map π = K ∙ e 0 := by
    rw [Submodule.map_sup, h_mem_2018, bot_sup_eq, Submodule.map_span, Set.image_singleton, h_loc_19231]
  have h_loc_8881 : (A ⊔ K ∙ w').map π = K ∙ e 1 := by
    rw [Submodule.map_sup, h_mem_2018, bot_sup_eq, Submodule.map_span, Set.image_singleton, h_loc_14968]
  set A' := A ⊔ K ∙ w ⊔ K ∙ w' with hA'
  have h_mem_503 : A ≤ A' := le_sup_left.trans le_sup_left
  have h_mem_1477 : w ∈ A' := Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self w))
  have h_mem_1029 : w' ∈ A' := Submodule.mem_sup_right (Submodule.mem_span_singleton_self w')
  have h_le_6789 : A ⊔ K ∙ w ≤ A' := le_sup_left
  have h_le_8044 : A ⊔ K ∙ w' ≤ A' := sup_le h_mem_503 le_sup_right
  have exists_det_difference_representation : A' ⊓ LinearMap.ker π ≤ A := by
    intro v wed_100
    have height_cons_one_le_sum := LinearMap.mem_ker.mp wed_100.2
    obtain ⟨y, hy, z', hz', rfl⟩ := Submodule.mem_sup.mp wed_100.1
    obtain ⟨frame_residual, hy0, z, hz, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hz
    obtain ⟨s', rfl⟩ := Submodule.mem_span_singleton.mp hz'
    have e0 := congrFun height_cons_one_le_sum 0
    have e1 := congrFun height_cons_one_le_sum 1
    simp [π, h_mem_1383 frame_residual hy0, h_mem_1529 frame_residual hy0, h_loc_22498, h_loc_21519, h_loc_4932, h_loc_24289] at e0 e1
    subst e0 e1
    simpa using hy0
  have hk : ∀ A₁, A ≤ A₁ → A' ⊓ LinearMap.ker π ≤ A₁ := fun A₁ h => exists_det_difference_representation.trans h
  obtain ⟨G', E, -, exists_square_parameter_configuration⟩ := h_loc_10636 L Ω K t x ht hx W (Fin 2 → K) G A' π
  have s1 := (exists_square_parameter_configuration A w h_mem_1477 M₁ (hk A le_rfl) h_mem_503).mp h1
  have s2 := (exists_square_parameter_configuration _ w' h_mem_1029 M₂ (hk _ le_sup_left) h_le_6789).mp h2
  have mul_vec_eq_zero_of_det_ne_zero := (exists_square_parameter_configuration A w' h_mem_1029 N₁ (hk A le_rfl) h_mem_503).mp h3
  have determinant_product_equations_of_pos := (exists_square_parameter_configuration _ w h_mem_1477 N₂ (hk _ le_sup_left) h_le_8044).mp h4
  rw [h_mem_2018, h_loc_19231] at s1
  rw [h_loc_24834, h_loc_14968] at s2
  rw [h_mem_2018, h_loc_14968] at mul_vec_eq_zero_of_det_ne_zero
  rw [h_loc_8881, h_loc_19231] at determinant_product_equations_of_pos
  have h_loc_8333 : {j | index_precedes o j (0 : Fin 2)} = ∅ := by ext j; fin_cases j <;> simp [h_loc_11950]
  have h_loc_15894 : {j | index_precedes o j (1 : Fin 2)} = {0} := by ext j; fin_cases j <;> simp [h_loc_11950]
  have h_loc_5584 : {j | index_precedes o' j (1 : Fin 2)} = ∅ := by ext j; fin_cases j <;> simp [h_loc_24133]
  have h_loc_3625 : {j | index_precedes o' j (0 : Fin 2)} = {1} := by ext j; fin_cases j <;> simp [h_loc_24133]
  have hc : ProjectiveKobayashiChain L Ω o G' e ![M₁ + E, M₂ + E] := by
    intro i; fin_cases i
    · show SiegelGeneratorStep L Ω G' (Submodule.span K (e '' {j | index_precedes o j 0})) (e 0) (M₁ + E)
      rw [h_loc_8333, Set.image_empty, Submodule.span_empty]; exact s1
    · show SiegelGeneratorStep L Ω G' (Submodule.span K (e '' {j | index_precedes o j 1})) (e 1) (M₂ + E)
      rw [h_loc_15894, Set.image_singleton]; exact s2
  have hc' : ProjectiveKobayashiChain L Ω o' G' e ![N₂ + E, N₁ + E] := by
    intro i; fin_cases i
    · show SiegelGeneratorStep L Ω G' (Submodule.span K (e '' {j | index_precedes o' j 0})) (e 0) (N₂ + E)
      rw [h_loc_3625, Set.image_singleton]; exact determinant_product_equations_of_pos
    · show SiegelGeneratorStep L Ω G' (Submodule.span K (e '' {j | index_precedes o' j 1})) (e 1) (N₁ + E)
      rw [h_loc_5584, Set.image_empty, Submodule.span_empty]; exact mul_vec_eq_zero_of_det_ne_zero
  have hd := h_loc_11122 L Ω K t x ht hx (Fin 2 → K) (Fin 2) o G' e _ hc o' _ hc'
  have hw1 := h_loc_16811 L Ω K t x ht hx B hB (Fin 2 → K) (Fin 2) o G' e _ hc o' _ hc'
  have exists_norm_reduction := h_loc_16811 L Ω K t x ht hx B hB (Fin 2 → K) (Fin 2) o' G' e _ hc' o _ hc
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hd hw1 exists_norm_reduction
  have hS : SamePowerClasses L Ω (M₁ + M₂) (N₁ + N₂) := fun V hV => by
    have h := hd V hV
    rw [show M₁ + E + (M₂ + E) = (M₁ + M₂) + (E + E) by abel,
      show N₂ + E + (N₁ + E) = (N₁ + N₂) + (E + E) by abel, vanishing_bound_add (M₁ + M₂), vanishing_bound_add (N₁ + N₂)] at h
    exact mul_right_cancel₀ (vanishing_bound_ne_zero _ V) h
  refine ⟨hS, ?_⟩
  have hX : B (M₁ + M₂) E = B (N₁ + N₂) E := ParameterIdentities.both hB hS.polynomial_expression_bound_map_of_monomials ParameterIdentities.rfl
  simp only [map_add, LinearMap.add_apply] at hw1 exists_norm_reduction hX
  rw [hB.symm E M₁, hB.symm E M₂, hB.symm E N₁, hB.symm E N₂] at hw1 exists_norm_reduction
  linarith

end w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

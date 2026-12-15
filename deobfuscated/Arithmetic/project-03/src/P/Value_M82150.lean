import P.RelationCountingBound_M57774
import P.CardSymSquareLe_M78776
import P.GramFormEqDivergencePow_M65050

noncomputable section
namespace w_arith.AbelianHeights_1.GradedOperatorExpansion
open ComplexArithmetic.K Matrix Complex NumberFieldEmbeddings_1 ArithmeticAnalysis w_arith.V.EffectiveForm_1

namespace polynomial_point_bound

variable {g M : ℕ} {δ : Type}

structure TorsionPhasePermutation (g M : ℕ) (δ : Type) where
  sub : CharacteristicPhaseAction g M
  perm : Equiv.Perm δ
  phase : δ → ℂ
  phase_pow_eq_one : ∀ j, phase j ^ (4 * M ^ 2) = 1

def TorsionPhasePermutation.PrescribedLocalFactors (Φ : Matrix (Fin g) (Fin g) ℂ → δ → ℂ) (k : ℕ) (t : TorsionPhasePermutation g M δ)
    (Ω W : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ theta_value_at_level M Ω = c • t.sub.null W ∧
    ∀ j, Φ Ω j ^ 4 = c ^ (4 * k) * (t.phase j * Φ W (t.perm j)) ^ 4

def TorsionPhasePermutation.torsion_phase_transformation (Φ : Matrix (Fin g) (Fin g) ℂ → δ → ℂ) (k : ℕ) (t : TorsionPhasePermutation g M δ) : Prop :=
  (∀ Ω, Adj_101 Ω → ∃ W, Adj_101 W ∧ t.PrescribedLocalFactors Φ k Ω W) ∧ ∀ W, Adj_101 W → ∃ Ω, Adj_101 Ω ∧ t.PrescribedLocalFactors Φ k Ω W

def TorsionPhasePermutation.value_1 (Φ : Matrix (Fin g) (Fin g) ℂ → δ → ℂ) (n : ℕ) (t : TorsionPhasePermutation g M δ)
    (W : Matrix (Fin g) (Fin g) ℂ) (j : δ) : ℂ :=
  (t.phase j * ((n : ℂ) * Φ W (t.perm j))) ^ 4

def TorsionPhasePermutation.exists_root_reflection_matrix : TorsionPhasePermutation g M δ :=
  ⟨⟨id, fun _ => 1, Function.surjective_id, fun _ => one_pow _, fun _ h => h⟩, Equiv.refl δ, fun _ => 1,
    fun _ => one_pow _⟩

def TorsionPhasePermutation.trans (r s : TorsionPhasePermutation g M δ) : TorsionPhasePermutation g M δ :=
  ⟨⟨s.sub.map ∘ r.sub.map, fun b => r.sub.phase b * s.sub.phase (r.sub.map b), s.sub.surjective.comp r.sub.surjective,
    fun b => by rw [mul_pow, r.sub.phase_pow_eq_one, s.sub.phase_pow_eq_one, one_mul], fun χ h => s.sub.perturbed_intersection_bound _ (r.sub.perturbed_intersection_bound χ h)⟩,
    r.perm.trans s.perm, fun j => r.phase j * s.phase (r.perm j),
    fun j => by rw [mul_pow, r.phase_pow_eq_one, s.phase_pow_eq_one, one_mul]⟩

variable {Φ : Matrix (Fin g) (Fin g) ℂ → δ → ℂ} {k : ℕ}

theorem TorsionPhasePermutation.identity_null_eq_theta (W : Matrix (Fin g) (Fin g) ℂ) :
    (TorsionPhasePermutation.exists_root_reflection_matrix : TorsionPhasePermutation g M δ).sub.null W = theta_value_at_level M W :=
  funext fun _ => one_mul _

theorem TorsionPhasePermutation.identity_phase_local_factors (Ω : Matrix (Fin g) (Fin g) ℂ) : (TorsionPhasePermutation.exists_root_reflection_matrix : TorsionPhasePermutation g M δ).PrescribedLocalFactors Φ k Ω Ω :=
  ⟨1, one_ne_zero, by rw [TorsionPhasePermutation.identity_null_eq_theta, one_smul], fun j => by simp [TorsionPhasePermutation.exists_root_reflection_matrix]⟩

theorem TorsionPhasePermutation.identity_torsion_phase : (TorsionPhasePermutation.exists_root_reflection_matrix : TorsionPhasePermutation g M δ).torsion_phase_transformation Φ k :=
  ⟨fun Ω h_mem_2487 => ⟨Ω, h_mem_2487, TorsionPhasePermutation.identity_phase_local_factors Ω⟩, fun Ω h_mem_2487 => ⟨Ω, h_mem_2487, TorsionPhasePermutation.identity_phase_local_factors Ω⟩⟩

theorem TorsionPhasePermutation.PrescribedLocalFactors.trans {r s : TorsionPhasePermutation g M δ} {Ω W Z : Matrix (Fin g) (Fin g) ℂ}
    (hr : r.PrescribedLocalFactors Φ k Ω W) (hs : s.PrescribedLocalFactors Φ k W Z) : (r.trans s).PrescribedLocalFactors Φ k Ω Z := by
  obtain ⟨c, c0, h₁, h₂⟩ := hr
  obtain ⟨d, d0, k₁, k₂⟩ := hs
  refine ⟨c * d, mul_ne_zero c0 d0, funext fun b => ?_, fun j => ?_⟩
  · simp only [h₁, Pi.smul_apply, CharacteristicPhaseAction.null, k₁, smul_eq_mul, Function.comp_apply, TorsionPhasePermutation.trans]
    ring
  · rw [h₂ j, mul_pow _ (Φ W _), k₂]
    simp only [TorsionPhasePermutation.trans, Equiv.trans_apply]
    ring

theorem analytic_evaluation_uniqueness (hΦ : theta_fourth_power_transformation M Φ k) (T : IntegralSymplecticAffineMap (Fin g)) :
    ∃ t : TorsionPhasePermutation g M δ, ∀ Ω W κ, Adj_101 Ω → Adj_101 W → T.symplectic_period_relation Ω W κ → t.PrescribedLocalFactors Φ k Ω W := by
  obtain ⟨s, π, ζ, hζ, h⟩ := hΦ T
  exact ⟨⟨s, π, ζ, hζ⟩, fun Ω W κ h_mem_2487 hW hT => ⟨κ, hT.1, (h Ω W κ h_mem_2487 hW hT).1, (h Ω W κ h_mem_2487 hW hT).2⟩⟩

theorem exists_torsion_transformation_with_local_factors (hΦ : theta_fourth_power_transformation M Φ k) {Ω W : Matrix (Fin g) (Fin g) ℂ} (h : Adj_101 Ω)
    (c : Relation.ReflTransGen NumberFieldEmbeddings_1.SiegelGeneratorStep Ω W) : ∃ t : TorsionPhasePermutation g M δ, t.torsion_phase_transformation Φ k ∧ t.PrescribedLocalFactors Φ k Ω W := by
  induction c with
  | refl => exact ⟨TorsionPhasePermutation.exists_root_reflection_matrix, TorsionPhasePermutation.identity_torsion_phase, TorsionPhasePermutation.identity_phase_local_factors _⟩
  | tail c st ih =>
    obtain ⟨r, r₁, r₂⟩ := ih
    obtain ⟨T, f, rfl, hf⟩ := NumberFieldEmbeddings_1.SiegelGeneratorStep.exists_orbit_approximation_and_period st
    obtain ⟨s, hs⟩ := analytic_evaluation_uniqueness hΦ T
    have key (Z) (int_109 : Adj_101 Z) : s.PrescribedLocalFactors Φ k Z (f Z) :=
      (hf Z int_109).2.2.elim fun κ hκ => hs _ _ κ int_109 (hf Z int_109).1 hκ
    refine ⟨r.trans s, ⟨fun X hX => ?_, fun Z int_109 => ?_⟩, r₂.trans (key _ (adjoint_approximation_of_generator_chain c h))⟩
    · obtain ⟨Y, hY, e⟩ := r₁.1 X hX
      exact ⟨_, (hf Y hY).1, e.trans (key Y hY)⟩
    · obtain ⟨Y, hY, rfl⟩ := (hf Z int_109).2.1
      obtain ⟨X, hX, e⟩ := r₁.2 Y hY
      exact ⟨X, hX, e.trans (key Y hY)⟩

theorem torsion_phase_scale_comparison {t t' : TorsionPhasePermutation g M δ} {Ω W Z : Matrix (Fin g) (Fin g) ℂ} (ht : t.PrescribedLocalFactors Φ k Ω W)
    (ht' : t'.PrescribedLocalFactors Φ k Ω Z) (n : ℕ) : ∃ c : ℂ, c ≠ 0 ∧ t.sub.null W = c • t'.sub.null Z ∧
      t.value_1 Φ n W = c ^ (4 * k) • t'.value_1 Φ n Z := by
  obtain ⟨c, hc, h₁, h₂⟩ := ht
  obtain ⟨d, hd, k₁, k₂⟩ := ht'
  refine ⟨c⁻¹ * d, mul_ne_zero (inv_ne_zero hc) hd, ?_, funext fun j => ?_⟩
  · rw [mul_smul, ← k₁, h₁, inv_smul_smul₀ hc]
  · have e := (h₂ j).symm.trans (k₂ j)
    have c0 : c ^ (4 * k) ≠ 0 := pow_ne_zero _ hc
    simp only [TorsionPhasePermutation.value_1, Pi.smul_apply, smul_eq_mul]
    apply mul_left_cancel₀ c0
    calc c ^ (4 * k) * (t.phase j * ((n : ℂ) * Φ W (t.perm j))) ^ 4
        = (n : ℂ) ^ 4 * (c ^ (4 * k) * (t.phase j * Φ W (t.perm j)) ^ 4) := by ring
      _ = (n : ℂ) ^ 4 * (d ^ (4 * k) * (t'.phase j * Φ Z (t'.perm j)) ^ 4) := by rw [e]
      _ = c ^ (4 * k) * ((c⁻¹ * d) ^ (4 * k) * (t'.phase j * ((n : ℂ) * Φ Z (t'.perm j))) ^ 4) := by
        rw [mul_pow c⁻¹, inv_pow]
        field_simp

private theorem norm_phase_mul_coeff (hM : M ≠ 0) (s : CharacteristicPhaseAction g M) (b c : FiniteRelationWitnesses (Fin g) M) :
    ‖s.phase b‖ = 1 ∧ ‖complex_relation_coefficient c‖ = 1 :=
  ⟨norm_eq_one_of_pow_eq_one (s.phase_pow_eq_one b) (by positivity), norm_eq_one_of_pow_eq_one (relation_factor_pow_eq_one c) (by positivity)⟩

private theorem automorphic_norm_eq (hM : M ≠ 0) (s : CharacteristicPhaseAction g M) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : Adj_101 Ω)
    (b : FiniteRelationWitnesses (Fin g) M) : ‖s.null Ω b‖ = ‖EvenAutomorphicFunctionConditions Ω (field_range_le_of_ratios_generate (s.map b))‖ := by
  rw [CharacteristicPhaseAction.null, theta_value_factorization h.1, norm_mul, norm_mul, (norm_phase_mul_coeff hM s b b).1,
    (norm_phase_mul_coeff hM s b _).2, one_mul, one_mul]

private theorem is_of_fin_order_relation_coeff (hM : M ≠ 0) (b : FiniteRelationWitnesses (Fin g) M) : IsOfFinOrder (complex_relation_coefficient b) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, relation_factor_pow_eq_one b⟩

private theorem phase_is_of_fin_order (hM : M ≠ 0) (s : CharacteristicPhaseAction g M) (b : FiniteRelationWitnesses (Fin g) M) :
    IsOfFinOrder (s.phase b) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, s.phase_pow_eq_one b⟩

private theorem card_sym_square_le (g : ℕ) : Fintype.card (Sym2 (Fin g)) ≤ (g + 1) ^ 2 := by
  rw [Sym2.card, Fintype.card_fin]
  exact Nat.choose_le_pow _ _

private theorem null_phase_condition (hM : M ≠ 0) (s : CharacteristicPhaseAction g M) (b : FiniteRelationWitnesses (Fin g) M) :
    has_bounded_polynomial_representation_1 {ξ | Adj_101 (exists_pos_period_on M ξ)} (2 * g + 2) fun ξ => s.null (exists_pos_period_on M ξ) b :=
  (((finite_matrix_estimate_holds g M (s.map b) none).mul_mem_add_filtration (is_of_fin_order_relation_coeff hM (s.map b))).mul_mem_add_filtration
    (phase_is_of_fin_order hM s b)).congr fun ξ hξ => by
      rw [CharacteristicPhaseAction.null, theta_value_factorization hξ.1, glued_value_none hξ.1, Option.elim_none, one_mul]

private theorem norm_theta_null_le (hM : M ≠ 0) (s : CharacteristicPhaseAction g M) {ξ : Sym2 (Fin g) → ℂ}
    (h : matrix_tolerance_condition (1 / (4 * (g + 1).factorial : ℕ)) (exists_pos_period_on M ξ)) (b : FiniteRelationWitnesses (Fin g) M) :
    ‖s.null (exists_pos_period_on M ξ) b‖ ≤ (12 ^ (4 * (g + 1).factorial * g) : ℕ) := by
  have local_pair_relation : 4 * (g + 1).factorial ≠ 0 := by positivity
  have k := h.exists_combined_theta_data (by positivity)
  generalize exists_pos_period_on M ξ = Ω at h k ⊢
  rw [automorphic_norm_eq hM _ k, ← period_entry_none k.1]
  exact (norm_period_matrix_entry_le local_pair_relation h _ _).trans_eq (by rw [Nat.cast_pow, Nat.cast_ofNat])

private theorem norm_phase_eq_one_1 (hM : M ≠ 0) (t : TorsionPhasePermutation g M δ) (j : δ) : ‖t.phase j‖ = 1 :=
  norm_eq_one_of_pow_eq_one (t.phase_pow_eq_one j) (by positivity)

private theorem norm_torsion_value (hM : M ≠ 0) (t : TorsionPhasePermutation g M δ) (n : ℕ) (W : Matrix (Fin g) (Fin g) ℂ) (j : δ) :
    ‖t.value_1 Φ n W j‖ = ‖(n : ℂ) * Φ W (t.perm j)‖ ^ 4 := by
  rw [TorsionPhasePermutation.value_1, norm_pow, norm_mul (t.phase j), norm_phase_eq_one_1 hM, one_mul]

private theorem symmetric_minor_inl [Fintype δ] {n A : ℕ} (hM : M ≠ 0) (hs : SiegelFamilyBounds M Φ n A) (t : TorsionPhasePermutation g M δ)
    (j : δ) : has_bounded_polynomial_representation_1 {ξ | Adj_101 (exists_pos_period_on M ξ)} (4 * (A + Fintype.card (Sym2 (Fin g)))) fun ξ =>
      t.value_1 Φ n (exists_pos_period_on M ξ) j :=
  ((hs.exists_bound_on_forms (t.perm j)).mul_mem_add_filtration
    (isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, t.phase_pow_eq_one j⟩)).pow 4

private theorem finite_and_card_torsion_phase_le [Fintype δ] (hM : M ≠ 0) (p : TorsionPhasePermutation g M δ → Prop) :
    Finite {t // p t} ∧ Nat.card {t // p t} ≤ (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) *
      (Fintype.card δ ^ Fintype.card δ * (4 * M ^ 2) ^ Fintype.card δ) := by
  have h : 0 < 4 * M ^ 2 := by positivity
  let f : {t // p t} → (FiniteRelationWitnesses (Fin g) M → FiniteRelationWitnesses (Fin g) M × Polynomial.nthRootsFinset (4 * M ^ 2) (1 : ℂ)) × (δ → δ) ×
      (δ → Polynomial.nthRootsFinset (4 * M ^ 2) (1 : ℂ)) := fun t =>
    (fun b => (t.1.sub.map b, ⟨t.1.sub.phase b, (Polynomial.mem_nthRootsFinset h 1).2 (t.1.sub.phase_pow_eq_one b)⟩),
      t.1.perm, fun j => ⟨t.1.phase j, (Polynomial.mem_nthRootsFinset h 1).2 (t.1.phase_pow_eq_one j)⟩)
  have inj : Function.Injective f := by
    rintro ⟨⟨s, π, ζ, hζ⟩, _⟩ ⟨⟨s', π', ζ', hζ'⟩, _⟩ e
    simp only [f, Prod.mk.injEq] at e
    obtain ⟨e₁, e₂, e₃⟩ := e
    have hs : s = s' := CharacteristicPhaseAction.ext (funext fun b => congrArg Prod.fst (congrFun e₁ b))
      (funext fun b => congrArg (·.2.1) (congrFun e₁ b))
    have hπ : π = π' := Equiv.ext (congrFun e₂)
    have hz : ζ = ζ' := funext fun j => congrArg Subtype.val (congrFun e₃ j)
    subst hs hπ hz
    rfl
  refine ⟨.of_injective f inj, (Nat.card_le_card_of_injective f inj).trans ?_⟩
  have e : Nat.card (FiniteRelationWitnesses (Fin g) M) = M ^ (2 * g) := by simp [two_mul, pow_add]
  have r : Nat.card (Polynomial.nthRootsFinset (4 * M ^ 2) (1 : ℂ)) ≤ 4 * M ^ 2 := by
    rw [Nat.card_eq_finsetCard]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  simp only [Nat.card_prod, Nat.card_fun, e, Nat.card_eq_fintype_card (α := δ)]
  gcongr

def theta_table_size (g M A : ℕ) : ℕ := (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) * ((A + 1) ^ A * (4 * M ^ 2) ^ A) +
  M ^ (2 * g) + (g + 1) ^ 2 + 4 * (A + (g + 1) ^ 2) + (2 * g + 2) + M ^ 2 * (2 * g + 2) * (4 * (g + 1).factorial) +
  12 ^ (4 * (g + 1).factorial * g) + A ^ 4 + A

theorem theta_table_size_le_lift {G G' : ℕ → ℕ} (hG : Lift G G') (g M A : ℕ) : theta_table_size g M A ≤ G' (g + M + A) := by
  have h := hG.1
  have lv : ∀ {x : ℕ}, x ≤ g + M + A → x ≤ G^[2] (g + M + A) := fun hx => hx.trans (h.le_iterate_of_growth _ _)
  have power_growth_estimate_of_le_pow : ∀ {x : ℕ}, x ≤ 1000 → x ≤ G^[2] (g + M + A) := fun hx => hx.trans (h.thousand_le_majorant _)
  have g2 := lv (x := g) (by omega)
  have M2 := lv (x := M) (by omega)
  have A2 := lv (x := A) (by omega)
  have two_le_parameter := power_growth_estimate_of_le_pow (x := 1) (by norm_num)
  have h_loc_9404 := power_growth_estimate_of_le_pow (x := 2) (by norm_num)
  have h_loc_7080 := power_growth_estimate_of_le_pow (x := 4) (by norm_num)
  have h_loc_319 := power_growth_estimate_of_le_pow (x := 12) (by norm_num)
  have tg : 2 * g ≤ G^[3] (g + M + A) := h.mat_101 h_loc_9404 g2
  have g1 : g + 1 ≤ G^[3] (g + M + A) := h.lev_100 g2 two_le_parameter
  have entrywise_finite_place_sum : M ^ 2 ≤ G^[3] (g + M + A) := h.pow_le_span_bounded_monomials M2 h_loc_9404
  have A1 : A + 1 ≤ G^[3] (g + M + A) := h.lev_100 A2 two_le_parameter
  have derivative_independence : A ^ 4 ≤ G^[3] (g + M + A) := h.pow_le_span_bounded_monomials A2 h_loc_7080
  have preserves_invariant_tensors : M ^ (2 * g) ≤ G^[4] (g + M + A) := h.pow_le_span_bounded_monomials (h.up M2 (by norm_num)) tg
  have weighted_polynomial_value : 4 * M ^ 2 ≤ G^[4] (g + M + A) := h.mat_101 (h.up h_loc_7080 (by norm_num)) entrywise_finite_place_sum
  have integral_and_residue_independent : (g + 1) ^ 2 ≤ G^[4] (g + M + A) := h.pow_le_span_bounded_monomials g1 (h.up h_loc_9404 (by norm_num))
  have h_le_5303 : 2 * g + 2 ≤ G^[4] (g + M + A) := h.lev_100 tg (h.up h_loc_9404 (by norm_num))
  have invariant_eq_prod_one_sub_sq : (g + 1).factorial ≤ G^[4] (g + M + A) := h.factorial_mul_exp_pow_le g1
  have weighted_polynomial_submodule_of_lattice_pairs : (A + 1) ^ A ≤ G^[4] (g + M + A) := h.pow_le_span_bounded_monomials A1 (h.up A2 (by norm_num))
  have tensor_action_measure_and_linearity : (4 * M ^ 2) ^ A ≤ G^[5] (g + M + A) := h.pow_le_span_bounded_monomials weighted_polynomial_value (h.up A2 (by norm_num))
  have intertwining_condition : M ^ (2 * g) * (4 * M ^ 2) ≤ G^[5] (g + M + A) := h.mat_101 preserves_invariant_tensors weighted_polynomial_value
  have complex_family_growth_of_derivative_test : (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) ≤ G^[6] (g + M + A) := h.pow_le_span_bounded_monomials intertwining_condition (h.up preserves_invariant_tensors (by norm_num))
  have extension_elimination_condition : (A + 1) ^ A * (4 * M ^ 2) ^ A ≤ G^[6] (g + M + A) := h.mat_101 (h.up weighted_polynomial_submodule_of_lattice_pairs (by norm_num)) tensor_action_measure_and_linearity
  have T1 := h.mat_101 complex_family_growth_of_derivative_test extension_elimination_condition
  have characters_agree_on_domain : A + (g + 1) ^ 2 ≤ G^[5] (g + M + A) := h.lev_100 (h.up A2 (by norm_num)) integral_and_residue_independent
  have multivariate_polynomial_condition_29 : 4 * (A + (g + 1) ^ 2) ≤ G^[6] (g + M + A) := h.mat_101 (h.up h_loc_7080 (by norm_num)) characters_agree_on_domain
  have transform_compatible : M ^ 2 * (2 * g + 2) ≤ G^[5] (g + M + A) := h.mat_101 (h.up entrywise_finite_place_sum (by norm_num)) h_le_5303
  have admissible_weight_valuation_bound_1 : 4 * (g + 1).factorial ≤ G^[5] (g + M + A) := h.mat_101 (h.up h_loc_7080 (by norm_num)) invariant_eq_prod_one_sub_sq
  have prime_local_pairing_lower_bounds : M ^ 2 * (2 * g + 2) * (4 * (g + 1).factorial) ≤ G^[6] (g + M + A) := h.mat_101 transform_compatible admissible_weight_valuation_bound_1
  have fg : 4 * (g + 1).factorial * g ≤ G^[6] (g + M + A) := h.mat_101 admissible_weight_valuation_bound_1 (h.up g2 (by norm_num))
  have prime_finset_condition_6 : 12 ^ (4 * (g + 1).factorial * g) ≤ G^[7] (g + M + A) := h.pow_le_span_bounded_monomials (h.up h_loc_319 (by norm_num)) fg
  have s2 := h.lev_100 T1 (h.up preserves_invariant_tensors (by norm_num))
  have mul_vec_eq_zero_of_det_ne_zero := h.lev_100 s2 (h.up integral_and_residue_independent (by norm_num))
  have determinant_product_equations_of_pos := h.lev_100 mul_vec_eq_zero_of_det_ne_zero (h.up multivariate_polynomial_condition_29 (by norm_num))
  have det_102 := h.lev_100 determinant_product_equations_of_pos (h.up h_le_5303 (by norm_num))
  have dominates_ackermann_of_graded_generators := h.lev_100 det_102 (h.up prime_local_pairing_lower_bounds (by norm_num))
  have inv_seven_mem_valuation_subring := h.lev_100 dominates_ackermann_of_graded_generators (h.up prime_finset_condition_6 (by norm_num))
  have h_loc_5823 := h.lev_100 inv_seven_mem_valuation_subring (h.up derivative_independence (by norm_num))
  have h_loc_2295 := h.lev_100 h_loc_5823 (h.up A2 (by norm_num))
  exact hG.le h_loc_2295 (by norm_num)

end polynomial_point_bound

open polynomial_point_bound in
theorem polynomial_point_le : polynomial_point_bound := by
  intro G G' hG g M k n A δ _ Φ hL _ _ hΦ hs
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold matrix_dimension_bound_1; positivity) hL).ne'
  have hD := theta_table_size_le_lift hG g M A
  generalize G' (g + M + A) = D at hD ⊢
  unfold theta_table_size at hD
  generalize hT : 12 ^ (4 * (g + 1).factorial * g) = T at hD
  obtain ⟨fin, card⟩ := finite_and_card_torsion_phase_le (g := g) (M := M) (δ := δ) hM (TorsionPhasePermutation.torsion_phase_transformation Φ k)
  let := Fintype.ofFinite {t : TorsionPhasePermutation g M δ // t.torsion_phase_transformation Φ k}
  have local_pair_relation : 4 * (g + 1).factorial ≠ 0 := by positivity
  have im : ∀ Ω : Matrix (Fin g) (Fin g) ℂ, Med_100 Ω → matrix_tolerance_condition (2 / (4 * (g + 1).factorial : ℕ)) Ω :=
    (reduced_period_matrix_domain g).reciprocal_radius_condition
  have one : (1 : ℝ) ≤ D := Nat.one_le_cast.2 (by have := Nat.one_le_pow 2 (g + 1) (Nat.succ_pos g); omega)
  have h_loc_9936 : ((12 ^ (4 * (g + 1).factorial * g) : ℕ) : ℝ) ≤ D := Nat.cast_le.2 (by rw [hT]; omega)
  have valuation_gram_form_le : (A : ℝ) ^ 4 ≤ D := by exact_mod_cast (show A ^ 4 ≤ D by omega)
  have unit : ∀ B, has_bounded_polynomial_representation_1 {ξ | Adj_101 (exists_pos_period_on M ξ)} B fun ξ => prod_units_zpow (0 : Sym2 (Fin g) →₀ ℕ) ξ * 1 :=
    fun B => ((has_bounded_polynomial_representation_1.const IsOfFinOrder.one).congr fun ξ _ => by simp [prod_units_zpow]).mono B.zero_le
  have binary_quadratic_value : ∀ (t : TorsionPhasePermutation g M δ) {ξ : Sym2 (Fin g) → ℂ},
      matrix_tolerance_condition (1 / (4 * (g + 1).factorial : ℕ)) (exists_pos_period_on M ξ) → ∀ j, ‖t.value_1 Φ n (exists_pos_period_on M ξ) j‖ ≤ D :=
    fun t ξ h j => (norm_torsion_value hM t n _ j).trans_le ((pow_le_pow_left₀ (norm_nonneg _)
      (hs.norm_le _ (h.exists_combined_theta_data (by positivity)) h _) 4).trans valuation_gram_form_le)
  let X : ComplexFibreFamily (Sym2 (Fin g)) (Der_100 g M) Unit δ {t : TorsionPhasePermutation g M δ // t.torsion_phase_transformation Φ k}
      (4 * k) 0 :=
    { domain := {ξ | Adj_101 (exists_pos_period_on M ξ)}
      reduced := {ξ | Med_100 (exists_pos_period_on M ξ)}
      base := fun t ξ => t.1.sub.null (exists_pos_period_on M ξ)
      fibre := fun _ _ => 1
      form := fun t ξ => t.1.value_1 Φ n (exists_pos_period_on M ξ)
      denominator := 0
      size := fun ξ => period_matrix_bound (exists_pos_period_on M ξ)
      isOpen := is_open_period_locus
      isPreconnected := preconnected_period_domain
      differential_identity := fun ξ hξ => Med_100.exi_130 hξ
      sub_add_mem_lattice_of_weierstrass_eq := fun ξ hξ t ht => orbit_approximation_add hξ ht
      left_witness := fun t b => ⟨_, null_phase_condition hM t.1.sub b⟩
      right_witness := fun _ _ => ⟨0, unit 0⟩
      exists_bound_scaled_gram_form := fun t j => ⟨_, (symmetric_minor_inl hM hs t.1 j).congr fun _ _ => (one_mul _).symm⟩
      conjugate := fun t t' ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := t.2.2 _ hξ
        obtain ⟨W, k₁, k₃⟩ := t'.2.1 Ω h₁
        obtain ⟨coordinate_values, rfl⟩ := exists_period_of_symmetric hM k₁.1
        obtain ⟨c, hc, e₁, e₂⟩ := torsion_phase_scale_comparison h₃ k₃ n
        exact ⟨coordinate_values, k₁, c, 1, hc, one_ne_zero, e₁, (one_smul _ _).symm, by rw [e₂, pow_zero, mul_one]⟩
      reduce := fun t ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := t.2.2 _ hξ
        obtain ⟨W, k₁, k₂⟩ := integral_scaling_avoid_primes h₁
        obtain ⟨u, k₃, k₄⟩ := exists_torsion_transformation_with_local_factors hΦ h₁ k₂
        obtain ⟨coordinate_values, rfl⟩ := exists_period_of_symmetric hM k₁.symm
        obtain ⟨c, hc, e₁, e₂⟩ := torsion_phase_scale_comparison h₃ k₄ n
        exact ⟨⟨u, k₃⟩, coordinate_values, k₁, c, 1, hc, one_ne_zero, e₁, (one_smul _ _).symm, by rw [e₂, pow_zero, mul_one]⟩
      upper := ⟨M ^ 2 * (2 * g + 2) * (4 * (g + 1).factorial), D,
        {ξ | matrix_tolerance_condition (1 / (4 * (g + 1).factorial : ℕ)) (exists_pos_period_on M ξ)},
        fun ξ hξ x => le_trans (mul_le_mul_of_nonneg_right (by gcongr; norm_num)
          (Finset.sum_nonneg fun i _ => mul_self_nonneg _)) (im _ hξ x),
        fun ξ hξ => matrix_tolerance_condition.exists_combined_theta_data (by positivity) hξ, fun ξ hξ B hB t ht => (im _ hξ).shift local_pair_relation hB ht,
        fun t ξ hξ => ⟨fun a => (norm_theta_null_le hM t.1.sub hξ a).trans h_loc_9936, fun _ => norm_one.trans_le one,
          binary_quadratic_value t.1 hξ⟩⟩
      lower := fun t ξ hξ => by
        obtain ⟨b, hb⟩ := Med_100.exists_theta_norm_ge_half_1 hξ hL
        obtain ⟨a, rfl⟩ := t.1.sub.surjective b
        exact ⟨⟨a, hb.trans_eq (automorphic_norm_eq hM _ (Med_100.exi_130 hξ) a).symm⟩, (), by norm_num⟩
      compact := fun r => ⟨_, compact_preimage_period_matrix hM (is_compact_bounded_period_matrices g r), fun ξ hξ => hξ.1.exi_130,
        fun ξ hξ k => ⟨hξ, k⟩⟩
      abs_diff_bound := fun t ξ hξ u _ v hd _ => by
        refine eq_zero_of_period_zero hM (Med_100.period_variation_of_differentiability hξ hL (period_matrix_is_symm v) (c := u)
          fun b => ?_)
        obtain ⟨a, rfl⟩ := t.1.sub.surjective b
        have p := norm_phase_mul_coeff hM t.1.sub a (t.1.sub.map a)
        have p0 : t.1.sub.phase a * complex_relation_coefficient (t.1.sub.map a) ≠ 0 := by
          rw [← norm_ne_zero_iff, norm_mul, p.1, p.2]
          norm_num
        have k := (hd a).const_mul (t.1.sub.phase a * complex_relation_coefficient (t.1.sub.map a))⁻¹
        simp only [CharacteristicPhaseAction.null, theta_value_factorization (period_matrix_is_symm _), ← mul_assoc (t.1.sub.phase a),
          mul_left_comm u, inv_mul_cancel_left₀ p0] at k
        simpa only [period_map_affine] using k }
  have c₂ : Fintype.card (FiniteRelationWitnesses (Fin g) M) = M ^ (2 * g) := by simp [two_mul, pow_add]
  have cS : Nat.card {t : TorsionPhasePermutation g M δ // t.torsion_phase_transformation Φ k} ≤
      (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) * ((A + 1) ^ A * (4 * M ^ 2) ^ A) := by
    refine card.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul ?_ ?_))
    · exact (Nat.pow_le_pow_left (by have := hs.card_le; omega) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) hs.card_le)
    · exact Nat.pow_le_pow_right (by positivity) hs.card_le
  have sized : X.Sized_1 D :=
    { card := ⟨(card_sym_square_le g).trans (by omega), by
        rw [show Fintype.card (Der_100 g M) = _ from c₂]; omega, by simp; omega,
        by have := hs.card_le; omega, by rw [← Nat.card_eq_fintype_card]; omega⟩
      degree := by simp [X]
      base := fun t a => (null_phase_condition hM t.1.sub a).mono (by omega)
      fibre := fun _ _ => unit _
      form := fun t j => ((symmetric_minor_inl hM hs t.1 j).mono (by have := card_sym_square_le g; omega)).congr
        fun _ _ => (one_mul _).symm
      upper := fun ξ hξ B hB t ht => by
        have k := (im _ hξ).shift local_pair_relation (le_trans (by omega) hB) ht
        exact ⟨matrix_tolerance_condition.exists_combined_theta_data (by positivity) k, fun s => ⟨fun a => (norm_theta_null_le hM s.1.sub k a).trans h_loc_9936,
          fun _ => norm_one.trans_le one, binary_quadratic_value s.1 k⟩⟩ }
  refine ⟨_, _, X, sized, fun χ hχ => ⟨12 ^ (2 * (g + 1).factorial * g), fun t ξ hξ => ?_⟩,
    fun r hr => ?_, fun _ _ => rfl, rfl, ⟨TorsionPhasePermutation.exists_root_reflection_matrix, TorsionPhasePermutation.identity_torsion_phase⟩, fun Ω h_mem_2487 => ?_⟩
  · obtain ⟨a, ha⟩ := t.1.sub.perturbed_intersection_bound χ hχ (torsion_card_le_degree_pow 4 (1, 0)) ⟨_, sub_zero _⟩
    exact ⟨a, (automorphic_norm_eq hM _ (Med_100.exi_130 hξ) _).trans_le (Med_100.period_exponential_decay hξ ha)⟩
  · obtain ⟨c, c0, hc⟩ := hr
    refine ⟨c ^ 4, by positivity, fun t ξ hξ => ?_⟩
    obtain ⟨j, hj⟩ := hc _ hξ
    refine ⟨t.1.perm.symm j, ?_⟩
    change _ * Real.exp (-(_ * period_matrix_bound (exists_pos_period_on M ξ))) ≤ ‖t.1.value_1 Φ n (exists_pos_period_on M ξ) (t.1.perm.symm j)‖
    rw [norm_torsion_value hM, Equiv.apply_symm_apply, norm_mul, Complex.norm_natCast]
    have n1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hs.pos
    calc c ^ 4 * Real.exp (-(4 * r * period_matrix_bound (exists_pos_period_on M ξ)))
        = (c * Real.exp (-(r * period_matrix_bound (exists_pos_period_on M ξ)))) ^ 4 := by
          rw [mul_pow, ← Real.exp_nat_mul]
          congr 2
          push_cast
          ring
      _ ≤ ‖Φ (exists_pos_period_on M ξ) j‖ ^ 4 := pow_le_pow_left₀ (by positivity) hj 4
      _ ≤ (n * ‖Φ (exists_pos_period_on M ξ) j‖) ^ 4 :=
          pow_le_pow_left₀ (norm_nonneg _) (le_mul_of_one_le_left (norm_nonneg _) n1) 4
  · obtain ⟨ξ, rfl⟩ := exists_period_of_symmetric hM h_mem_2487.1
    exact ⟨ξ, h_mem_2487, TorsionPhasePermutation.identity_null_eq_theta _, funext fun j => by simp [X, TorsionPhasePermutation.value_1, TorsionPhasePermutation.exists_root_reflection_matrix]⟩

end w_arith.AbelianHeights_1.GradedOperatorExpansion

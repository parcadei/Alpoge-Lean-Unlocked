import P.WeightedIrreducibilityBounds_M28334
import P.ExistsAlgClosedValuationExtension_M51503
import P.ExistsComplexAutomorphismExtending_M52192
import P.ExistsBoxDivisorOfRationalSpan_M32496
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.PointedDifferentialAlgebra
open Matrix Complex SiegelGeometry NumberField
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 complex_vector_height NaturalScalarFamilyCondition definable_coordinate_bounds OrthogonalMatrixSplitting bounded_lift_relation bounded_period_condition witt_coordinate_bound_3 finite_family_number_field_valuation_condition number_field_valuation_condition_167 integral_differential_tensor_lattice valuation_subspace_2 ht DifferentialHeightData matrix_subspace_map_condition preserves_tagged_data TorusCoordinateRealization valuation_pair_condition_2 FiniteVariableFamily witt_lift_valuation_level_condition Gal_100 InvolutionPreservingRepresentation map_mod_principal)
open is_admissible_matrix.complex_span_of_rational_vectors (ArithmeticProjectorData norm_sq_mul_pow_le_sum_of_squares Ext intermediate_field_relation_hypothesis norm_bound_galois_field_condition exists_local_siegel_curve_relations eigenvalue_matrix_condition number_field_condition_1)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

def IntegralFieldRealization (f : ℝ → ℝ) : Prop := ∃ c : ℕ, ∀ A : ℝ, 2 ≤ A → 0 ≤ f A ∧ f A ≤ A ^ c
namespace IntegralFieldRealization
variable {f f' : ℝ → ℝ}
theorem const (a : ℕ) : IntegralFieldRealization fun _ => a := ⟨a, fun A hA => ⟨Nat.cast_nonneg a,
  le_trans (show (a : ℝ) ≤ 2 ^ a by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two hA a)⟩⟩
theorem tendsto_of_flat_valuation_transfer : IntegralFieldRealization fun _ => 1 := by simpa using const 1
theorem exists_rescaled_parameter_bounds : IntegralFieldRealization fun _ => 2 := by simpa using const 2
theorem analytic_at_matrix_of : IntegralFieldRealization fun A => A := ⟨1, fun A h => ⟨by linarith, by simp⟩⟩
theorem mul (h : IntegralFieldRealization f) (h' : IntegralFieldRealization f') : IntegralFieldRealization fun A => f A * f' A := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  exact ⟨c + c', fun A hA => ⟨mul_nonneg (h A hA).1 (h' A hA).1, by
    rw [pow_add]; exact mul_le_mul (h A hA).2 (h' A hA).2 (h' A hA).1 (by positivity)⟩⟩
theorem add (h : IntegralFieldRealization f) (h' : IntegralFieldRealization f') : IntegralFieldRealization fun A => f A + f' A := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  refine ⟨c + c' + 1, fun A hA => ⟨add_nonneg (h A hA).1 (h' A hA).1, ?_⟩⟩
  have a := (h A hA).2.trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_right c c'))
  have b := (h' A hA).2.trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_left c' c))
  have := mul_le_mul_of_nonneg_left hA (show 0 ≤ A ^ (c + c') by positivity)
  rw [pow_succ]
  show f A + f' A ≤ _
  linarith
theorem pow (h : IntegralFieldRealization f) (n : ℕ) : IntegralFieldRealization fun A => f A ^ n := by
  obtain ⟨c, h⟩ := h
  exact ⟨c * n, fun A hA => ⟨pow_nonneg (h A hA).1 n, by rw [pow_mul]; exact pow_le_pow_left₀ (h A hA).1 (h A hA).2 n⟩⟩
end IntegralFieldRealization

theorem polynomial_backward_orbit_and {P Q : ℕ → Prop} (h : ThresholdIndexedPath P) (h' : ThresholdIndexedPath Q) : ThresholdIndexedPath fun M => P M ∧ Q M :=
  let ⟨a, ha, h₁⟩ := h
  let ⟨b, hb, h₂⟩ := h'
  ⟨a * b, Nat.mul_pos ha hb, fun M h0 hd => ⟨h₁ M h0 ((dvd_mul_right a b).trans hd), h₂ M h0 ((dvd_mul_left b a).trans hd)⟩⟩
theorem supported_mono_of_le {P Q : ℕ → Prop} (h : ThresholdIndexedPath P) (h' : ∀ M, 0 < M → P M → Q M) : ThresholdIndexedPath Q :=
  let ⟨a, ha, h₁⟩ := h
  ⟨a, ha, fun M h0 hd => h' M h0 (h₁ M h0 hd)⟩
theorem backward_orbit_bounded_forall (P : ℕ → ℕ → Prop) (n : ℕ) (h : ∀ a < n, ThresholdIndexedPath (P a)) : ThresholdIndexedPath fun M => ∀ a < n, P a M := by
  induction n with
  | zero => exact ⟨1, one_pos, fun _ _ _ a ha => absurd ha (Nat.not_lt_zero a)⟩
  | succ n ih =>
    exact supported_mono_of_le (polynomial_backward_orbit_and (ih fun a ha => h a (Nat.lt_succ_of_lt ha)) (h n n.lt_succ_self)) fun M _ x a ha =>
      (Nat.lt_succ_iff_lt_or_eq.1 ha).elim (x.1 a) fun e => e ▸ x.2
theorem norm_exp_partial_sum_le (f : ℕ → ℕ) (n : ℕ) : ∃ c, ∀ a ≤ n, f a ≤ c := ⟨∑ a ∈ Finset.range (n + 1), f a, fun _ ha =>
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le ha))⟩

theorem coordinate_reduction_hom : MatrixSubmoduleGeometry.constraint_indicator_product := MatrixSubmoduleGeometry.coordinate_reduction_hom MatrixSubmoduleGeometry.exists_box_divisor_of_rational_span
theorem exists_extension_matrix_data (k : Equ_100) [FiniteDimensional ℚ k] : NumberField k := NumberField.of_module_finite ℚ k
theorem find_le_of_exists_le {k k' : Equ_100} (h : k ≤ k') [FiniteDimensional ℚ k'] : FiniteDimensional ℚ k :=
  Module.Finite.of_injective (IntermediateField.inclusion h).toLinearMap (IntermediateField.inclusion h).injective
theorem hypersurface_bound_of_jacobian (k : Equ_100) [FiniteDimensional ℚ k] {x : ℂ} (h : x ∈ k) : IsAlgebraic ℚ x :=
  IntermediateField.isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (⟨x, h⟩ : k))
theorem mul_vec_mem_of_mem_adjoin (σ : ℂ ≃+* ℂ) {s : Set ℂ} {k : Equ_100} (h : ∀ a ∈ s, σ a ∈ k) :
    ∀ a ∈ IntermediateField.adjoin ℚ s, σ a ∈ k := fun _ ha =>
  IntermediateField.adjoin_le_iff (T := k.comap (σ : ℂ →+* ℂ).toRatAlgHom).2 h ha
theorem agree_on_adjoin (σ σ' : ℂ ≃+* ℂ) {s : Set ℂ} (h : ∀ a ∈ s, σ a = σ' a) : ∀ a ∈ IntermediateField.adjoin ℚ s, σ a = σ' a :=
  fun _ ha => IntermediateField.adjoin_le_iff (T := ((σ : ℂ →+* ℂ).eqLocusField (σ' : ℂ →+* ℂ)).toIntermediateField
    fun q => by simp [RingHom.mem_eqLocusField]).2 h ha

theorem lie_102 {k k' : Equ_100} (h : k ≤ k') [FiniteDimensional ℚ k'] {κ : Type} (x : κ → k') {E : ℝ}
    (hE : (Module.finrank ℚ k' : ℝ) ≤ E * Module.finrank ℚ k) : ∃ S : Finset (κ → ℂ), (S.card : ℝ) ≤ E ∧
      ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → (fun i => σ (x i)) ∈ S := by
  classical
  have := find_le_of_exists_le h
  have a : FiniteDimensional ℚ (IntermediateField.extendScalars h) := ‹FiniteDimensional ℚ k'›
  have b : FiniteDimensional k (IntermediateField.extendScalars h) := Module.Finite.of_restrictScalars_finite ℚ _ _
  have c : Module.finrank ℚ k * Module.finrank k (IntermediateField.extendScalars h) = Module.finrank ℚ k' :=
    Module.finrank_mul_finrank ℚ k (IntermediateField.extendScalars h)
  refine ⟨Finset.univ.image fun (φ : IntermediateField.extendScalars h →ₐ[k] ℂ) i => φ ⟨x i, (x i).2⟩, ?_,
    fun σ hσ => Finset.mem_image.2 ⟨⟨(σ : ℂ →+* ℂ).comp (algebraMap _ ℂ), fun a => hσ a a.2⟩, Finset.mem_univ _, rfl⟩⟩
  refine le_trans (Nat.cast_le.2 (Finset.card_image_le.trans (AlgHom.card k _ ℂ).le)) ?_
  rw [← c, Nat.cast_mul, mul_comm] at hE
  exact le_of_mul_le_mul_right hE (Nat.cast_pos.2 Module.finrank_pos)

theorem preserves_tagged_data_symm {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : preserves_tagged_data O σ) : preserves_tagged_data O σ.symm := by
  intro a ha hO
  obtain ⟨b, rfl⟩ := σ.surjective a
  have hb : IsAlgebraic ℚ b := by simpa using ha.algHom (σ.symm : ℂ →+* ℂ).toRatAlgHom
  rw [σ.symm_apply_apply, Valuation.map_sub_swap]
  refine h b hb (by_contra fun n => ?_)
  have exi_122 : b ≠ 0 := by rintro rfl; exact n (zero_mem O)
  have l : O.valuation b⁻¹ < 1 := by
    rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, inv_inv]; exact .inr n
  have := O.valuation.map_add_lt (h _ hb.inv ((O.valuation_le_one_iff _).1 l.le)) l
  rw [sub_add_cancel, ← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, map_inv₀, inv_inv] at this
  exact this.elim (inv_ne_zero ((map_ne_zero σ).2 exi_122)) fun x => x hO

theorem double_pair_locus_eq {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : preserves_tagged_data O σ) {M : ℕ} (M0 : 0 < M) (h_loc_9582 : 8 ∣ M)
    (v : O.valuation (M : ℂ) = 1) : σ (galois_equivariant_correspondence_growth.dou_100 M) = galois_equivariant_correspondence_growth.dou_100 M := by
  obtain ⟨a, ha⟩ := h_loc_9582
  refine weighted_degree_sequence_condition.local_analytic_sublevel_bound_1.map_root_of_unity_of_valuation_one (n := M ^ 3) h (by rw [Nat.cast_pow, map_pow, v, one_pow]) ?_
  rw [show M ^ 3 = 8 * M ^ 2 * a by rw [pow_succ]; nth_rewrite 2 [ha]; ring, pow_mul]
  exact (congrArg (· ^ a) (weighted_degree_sequence_condition.local_analytic_sublevel_bound_1.exponential_period_and_fourth_power M0).1).trans (one_pow a)
theorem automorphism_fixes_double_pair_locus {σ : ℂ ≃+* ℂ} {M : ℕ} (M0 : 0 < M) (h : σ (galois_equivariant_correspondence_growth.dou_100 M) = galois_equivariant_correspondence_growth.dou_100 M) : σ (SiegelGeometry.dou_100 M) = SiegelGeometry.dou_100 M := by
  rw [← (weighted_degree_sequence_condition.local_analytic_sublevel_bound_1.exponential_period_and_fourth_power M0).2, map_pow]; exact congrArg (· ^ 4) h

section
variable {κ : Type}
theorem coordinate_estimate_eq {x y : κ → ℂ} (h : HomogeneousEliminationData x y) : definable_coordinate_bounds y = definable_coordinate_bounds x := by
  obtain ⟨s, s0, rfl⟩ := h
  ext k; simp [definable_coordinate_bounds, mul_div_mul_left _ _ s0]
theorem commutator_expansion_quotient (σ : ℂ ≃+* ℂ) (x : κ → ℂ) : definable_coordinate_bounds (fun i => σ (x i)) = fun i => σ (definable_coordinate_bounds x i) := by ext i; simp [definable_coordinate_bounds]
theorem homogeneous_of_coordinate_eq {x y : κ → ℂ} (h : definable_coordinate_bounds y = definable_coordinate_bounds x) : HomogeneousEliminationData x y := by
  have z : ∀ j, y j = 0 ↔ x j = 0 := fun j => by
    have : y j / y j = x j / x j := congrFun h (j, j)
    by_cases a : x j = 0 <;> by_cases b : y j = 0 <;> simp_all
  by_cases hx : ∀ j, x j = 0
  · exact ⟨1, one_ne_zero, funext fun j => by simp [hx j, (z j).2 (hx j)]⟩
  obtain ⟨j, hj⟩ := not_forall.1 hx
  have hy : y j ≠ 0 := fun e => hj ((z j).1 e)
  refine ⟨y j / x j, div_ne_zero hy hj, funext fun i => ?_⟩
  have : y i / y j = x i / x j := congrFun h (i, j)
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp at this ⊢
  linear_combination this
variable [Fintype κ]
theorem ht_nonneg_of_number_field {k : Equ_100} [NumberField k] (y : κ → k) : 0 ≤ ht y :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
theorem conjugate_coordinate_estimate (h0 : integral_differential_tensor_lattice) {v : κ → ℂ} (σ : ℂ ≃+* ℂ) {k k' : Equ_100} [NumberField k] [NumberField k'] {y : κ × κ → k}
    {y' : κ × κ → k'} (hy : ∀ i, (y i : ℂ) = definable_coordinate_bounds v i) (hy' : ∀ i, (y' i : ℂ) = σ (definable_coordinate_bounds v i)) {q : ℕ}
    (hq : Fintype.card κ ^ 2 ≤ q) : ht y' ≤ q * ht y := by
  rcases eq_or_ne v 0 with rfl | v0
  · have : y' = 0 := funext fun i => Subtype.ext (by simp [hy', definable_coordinate_bounds])
    rw [this]
    exact le_trans (by simp [ht]) (mul_nonneg (Nat.cast_nonneg q) (ht_nonneg_of_number_field y))
  have a := ((h0.1 κ fun i => σ (v i)).2.2.2 k' y' (fun e => v0 (funext fun i => by simpa using congrFun e i))
    (by rw [commutator_expansion_quotient]; exact hy')).2
  rw [(h0.1 κ v).2.2.1] at a
  exact a.trans ((mul_le_mul_of_nonneg_left ((h0.1 κ v).2.2.2 k y v0 hy).1 (by positivity)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hq) (ht_nonneg_of_number_field y)))
end

section
variable {k : Equ_100} [NumberField k] {P P' Q : ValuationSubring ℂ → Prop} {t t' : ℝ}
theorem differential_height_data_mono (h : DifferentialHeightData k P t) (hQ : ∀ O, Q O → P O) (ht : t ≤ t') : DifferentialHeightData k Q t' := fun S hS =>
  (h S fun v wed_100 => (hS v wed_100).imp fun O a => ⟨hQ O a.1, a.2⟩).trans (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _))
theorem differential_height_of_local (ht : 0 ≤ t) (h : ∀ O, P O → DifferentialHeightData k P t) : DifferentialHeightData k P t := fun S hS => by
  rcases S.eq_empty_or_nonempty with rfl | ⟨v, wed_100⟩
  · simpa using mul_nonneg ht (Nat.cast_nonneg _)
  · obtain ⟨O, a, -⟩ := hS v wed_100
    exact h O a S hS
theorem differential_height_of_cover (wt : FiniteVariableFamily) (h : DifferentialHeightData k P t) (h' : DifferentialHeightData k P' t')
    (hQ : ∀ O, (∃ p : ℕ, p.Prime ∧ O.valuation (p : ℂ) < 1) → Q O → P O ∨ P' O) : DifferentialHeightData k Q (t + t') := by
  have := (wt k).1 Bool Finset.univ (fun b => cond b P P') (fun b => cond b t t') Q (by rintro (_ | _) - <;> assumption)
    fun O a b => (hQ O a b).elim (fun x => ⟨true, Finset.mem_univ _, x⟩) fun x => ⟨false, Finset.mem_univ _, x⟩
  simpa using this
theorem differential_height_of_finite_cover (wt : FiniteVariableFamily) {ι : Type} (s : Finset ι) (R : ι → ValuationSubring ℂ → Prop) (h : ∀ i ∈ s, DifferentialHeightData k (R i) t)
    (hQ : ∀ O, (∃ p : ℕ, p.Prime ∧ O.valuation (p : ℂ) < 1) → Q O → ∃ i ∈ s, R i O) : DifferentialHeightData k Q (s.card * t) := by
  simpa using (wt k).1 ι s R (fun _ => t) Q h hQ
theorem differential_height_add (wt : FiniteVariableFamily) {M : ℕ} (M0 : 0 < M) (h : DifferentialHeightData k (fun O => Q O ∧ O.valuation (M : ℂ) = 1) t) : DifferentialHeightData k Q (t + M) :=
  differential_height_data_mono (differential_height_of_cover wt h ((wt k).2.1 M M0) fun O _ b =>
    ((O.valuation_le_one_iff _).2 (natCast_mem O M)).eq_or_lt.imp (fun x => ⟨b, x⟩) _root_.id) (fun _ => _root_.id)
    (by linarith [Real.log_le_self (Nat.cast_nonneg (α := ℝ) M)])
end

theorem finite_index_span_condition_mono {m n : Type} {U : Submodule ℚ (Matrix m n ℚ)} {N N' : ℕ} (h : finite_index_span_condition U N) (hN : N ≤ N') : finite_index_span_condition U N' :=
  le_trans h (Submodule.span_mono fun _ ⟨a, B, b, c⟩ => ⟨a, B, fun i j => (b i j).trans (Int.ofNat_le.2 hN), c⟩)
theorem homogeneous_bound_prod_pow {𝔩 : Lie (g + r)} {N N' : ℕ} (h : PolynomialExpressionBound 𝔩 N) (hN : N ≤ N') : PolynomialExpressionBound 𝔩 N' := h.imp fun _ x => ⟨x.1,
  le_trans x.2 (Submodule.span_mono fun _ y => ⟨y.1, y.2.imp fun _ z => ⟨fun i j => (z.1 i j).trans (Int.ofNat_le.2 hN), z.2⟩⟩)⟩
theorem bounded_lift_relation_mono {𝔲 : Sub r} {X X' : ℝ} {T T' : WittCoordinateLift (g + r)} (h : bounded_lift_relation 𝔲 X T T') (hX : X ≤ X') : bounded_lift_relation 𝔲 X' T T' :=
  let ⟨q, N, a, b⟩ := h
  ⟨q, N, a.trans hX, b⟩
theorem bounded_lift_nonneg {𝔲 : Sub r} {X : ℝ} {T T' : WittCoordinateLift (g + r)} (h : bounded_lift_relation 𝔲 X T T') : 0 ≤ X :=
  let ⟨_, N, a, _⟩ := h
  (Nat.cast_nonneg N).trans a
theorem bounded_period_mono {𝔲 : Sub r} {B B' : ℕ} {T : WittCoordinateLift (g + r)} (h : bounded_period_condition 𝔲 B T) (hB : B ≤ B') : bounded_period_condition 𝔲 B' T :=
  let ⟨n, a, b, c, d⟩ := h
  ⟨n, a, b, c, homogeneous_bound_prod_pow d hB⟩
theorem witt_coordinate_bound_mono {X X' : ℝ} {T : WittCoordinateLift (g + r)} (h : witt_coordinate_bound_3 X T) (hX : X ≤ X') : witt_coordinate_bound_3 X' T :=
  let ⟨γ, N, a, b, c⟩ := h
  ⟨γ, N, a, b.trans hX, c⟩
theorem orthogonal_splitting_sup {𝔲 𝔳 : Sub r} (h : OrthogonalMatrixSplitting 𝔲) (h' : OrthogonalMatrixSplitting 𝔳) : OrthogonalMatrixSplitting (𝔲 ⊔ 𝔳) := fun S hS => by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hS
  exact (h a ha).add (h' b hb)
end is_admissible_matrix.PointedDifferentialAlgebra

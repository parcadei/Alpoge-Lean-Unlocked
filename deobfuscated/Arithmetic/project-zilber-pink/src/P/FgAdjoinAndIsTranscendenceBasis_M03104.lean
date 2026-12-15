import P.ExistsBoundedCounterexampleCondition_M04601
import P.PrimeQuotientSubstitutionRelations_M47962
import P.FlatConditionTranspose_M75895

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.power_series_evaluation_condition
open Matrix finite_scale_index.L finite_scale_index.growth_subalgebra
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open binary_lie_comparison_property (SeparatedWeightBounds)
variable {F : Type} [Field F] (O : ValuationSubring F) {a b c : Type} {n l : ℕ}
def GeneratedFunctionAlgebra (g : Matrix a b F) : Prop := ∀ i j, g i j ∈ O
def CanonicalAnticommutationRelations (E E' : Matrix (Fin n) b F) : Prop := ∃ k k' : transform_compatible n F, GeneratedFunctionAlgebra O k ∧ GeneratedFunctionAlgebra O k' ∧ k' * k = 1 ∧ E' = k * E
variable {O} {E E' E'' : Matrix (Fin n) b F}
theorem GeneratedFunctionAlgebra.mul [Fintype b] {g : Matrix a b F} {h : Matrix b c F} (u : GeneratedFunctionAlgebra O g) (v : GeneratedFunctionAlgebra O h) : GeneratedFunctionAlgebra O (g * h) := fun i j => by
  rw [Matrix.mul_apply]; exact sum_mem fun k _ => mul_mem (u i k) (v k j)
theorem GeneratedFunctionAlgebra.add {g h : Matrix a b F} (u : GeneratedFunctionAlgebra O g) (v : GeneratedFunctionAlgebra O h) : GeneratedFunctionAlgebra O (g + h) := fun i j => add_mem (u i j) (v i j)
theorem GeneratedFunctionAlgebra.fg_adjoin_and_is_transcendence_basis {g h : Matrix a b F} (u : GeneratedFunctionAlgebra O g) (v : GeneratedFunctionAlgebra O h) : GeneratedFunctionAlgebra O (g - h) := fun i j => sub_mem (u i j) (v i j)
theorem GeneratedFunctionAlgebra.smul {g : Matrix a b F} (u : GeneratedFunctionAlgebra O g) {x : F} (h : x ∈ O) : GeneratedFunctionAlgebra O (x • g) := fun i j => mul_mem h (u i j)
theorem diagonal_mem_generated_algebra {d : Fin n → F} (h : ∀ i, d i ∈ O) : GeneratedFunctionAlgebra O (diagonal d) := fun i j => by
  rw [diagonal_apply]; split_ifs; exacts [h i, zero_mem _]
theorem exists_bounded_weight_map : GeneratedFunctionAlgebra O (1 : transform_compatible n F) := diagonal_mem_generated_algebra fun _ => one_mem _
theorem CanonicalAnticommutationRelations.exists_root_reflection_matrix : CanonicalAnticommutationRelations O E E := ⟨1, 1, exists_bounded_weight_map, exists_bounded_weight_map, one_mul _, (Matrix.one_mul _).symm⟩
theorem CanonicalAnticommutationRelations.symm : CanonicalAnticommutationRelations O E E' → CanonicalAnticommutationRelations O E' E := fun ⟨k, k', u, v, e, r⟩ =>
  ⟨k', k, v, u, mul_eq_one_comm.1 e, by rw [r, ← Matrix.mul_assoc, e, Matrix.one_mul]⟩
theorem CanonicalAnticommutationRelations.trans : CanonicalAnticommutationRelations O E E' → CanonicalAnticommutationRelations O E' E'' → CanonicalAnticommutationRelations O E E'' := fun ⟨k, k', u, v, e, r⟩ ⟨h, h', u', v', e', r'⟩ =>
  ⟨h * k, k' * h', u'.mul u, v.mul v', by rw [mul_assoc, ← mul_assoc h', e', one_mul, e], by rw [r', r, Matrix.mul_assoc]⟩
theorem CanonicalAnticommutationRelations.mul [Fintype b] (h : CanonicalAnticommutationRelations O E E') (g : Matrix b c F) : CanonicalAnticommutationRelations O (E * g) (E' * g) :=
  let ⟨k, k', u, v, e, r⟩ := h; ⟨k, k', u, v, e, by rw [r, Matrix.mul_assoc]⟩
theorem CanonicalAnticommutationRelations.smul (h : CanonicalAnticommutationRelations O E E') (x : F) : CanonicalAnticommutationRelations O (x • E) (x • E') :=
  let ⟨k, k', u, v, e, r⟩ := h; ⟨k, k', u, v, e, by rw [r, Matrix.mul_smul]⟩
theorem CanonicalAnticommutationRelations.analytic_growth_of_local_bounds {x : F} (z : x ≠ 0) (h : CanonicalAnticommutationRelations O (x • E) (x • E')) : CanonicalAnticommutationRelations O E E' := by
  simpa only [inv_smul_smul₀ z] using h.smul x⁻¹
theorem anticommutation_of_unit_mul {W : Type} [CommRing W] {f : W →+* F} (h : ∀ w, f w ∈ O) {k : transform_compatible n W} (u : IsUnit k) : CanonicalAnticommutationRelations O E (k.map f * E) :=
  let ⟨k', e⟩ := u.exists_left_inv
  ⟨k.map f, k'.map f, fun _ _ => h _, fun _ _ => h _, by rw [← Matrix.map_mul, e]; exact map_one f.mapMatrix, rfl⟩

variable {A A' g g' : transform_compatible n F}
theorem proj (e : A' * A = 1) {x : Fin n → F} (hx : ∀ i, x i ∈ O) (S : Fin n → Prop) [DecidablePred S]
    (h : ∀ i j, S i → ¬ S j → ∃ c ∈ O, c * (x j - x i) = 1) (u : GeneratedFunctionAlgebra O (A * diagonal x * A')) :
    GeneratedFunctionAlgebra O (A * diagonal (fun i => if S i then 1 else 0) * A') := by
  have k : ∀ c ∈ O, GeneratedFunctionAlgebra O (A * diagonal (fun _ => c) * A') := fun c m => by
    rw [← smul_one_eq_diagonal, Matrix.mul_smul, mul_one, Matrix.smul_mul, mul_eq_one_comm.1 e]; exact exists_bounded_weight_map.smul m
  let C : Subsemiring (Fin n → F) :=
    { carrier := {d | GeneratedFunctionAlgebra O (A * diagonal d * A')}
      mul_mem' := fun u v => by
        have := GeneratedFunctionAlgebra.mul u v
        rwa [mul_assoc, ← mul_assoc A', ← mul_assoc A', e, one_mul, ← mul_assoc, mul_assoc A, diagonal_mul_diagonal] at this
      one_mem' := k 1 (one_mem _)
      add_mem' := fun u v => by have := GeneratedFunctionAlgebra.add u v; rwa [← add_mul, ← mul_add, diagonal_add] at this
      zero_mem' := k 0 (zero_mem _) }
  let y : Fin n → C := fun i => ⟨x, u⟩ + ⟨_, k _ (neg_mem (hx i))⟩
  obtain ⟨r, s, t⟩ : IsCoprime (∏ i with S i, y i) (∏ j with ¬ S j, y j) :=
    .prod_left fun i hi => .prod_right fun j hj => by
      obtain ⟨c, m, q⟩ := h i j (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2
      exact ⟨⟨_, k c m⟩, ⟨_, k _ (neg_mem m)⟩, Subtype.ext (funext fun z => by
        show c * (x z + -x i) + -c * (x z + -x j) = 1
        linear_combination q)⟩
  have z : ∀ (T : Finset _) i, i ∈ T → (∏ j ∈ T, y j).1 i = 0 := fun T i m => by
    rw [SubmonoidClass.coe_finset_prod, Finset.prod_apply]
    exact Finset.prod_eq_zero m (add_neg_cancel _)
  have w : (fun i => if S i then 1 else 0) = (s * ∏ j with ¬ S j, y j).1 := funext fun i => by
    have q : r.1 i * (∏ i with S i, y i).1 i + s.1 i * (∏ j with ¬ S j, y j).1 i = 1 := congrFun (congrArg Subtype.val t) i
    show _ = s.1 i * (∏ j with ¬ S j, y j).1 i
    split_ifs with d
    · rwa [z _ i (Finset.mem_filter.2 ⟨Finset.mem_univ _, d⟩), mul_zero, zero_add, eq_comm] at q
    · rw [z _ i (Finset.mem_filter.2 ⟨Finset.mem_univ _, d⟩), mul_zero]
  exact w ▸ (s * ∏ j with ¬ S j, y j).2

variable {H : WeightedLieBasis n l} {μ : Fin l → ℤ}
variable (H μ F) in
def IsScaledOrthogonalProjection (w : ℤ) : transform_compatible n F := diagonal fun i => if H.wt i ⬝ᵥ μ = w then 1 else 0
theorem generated_algebra_of_right_inverse (γ : PairedRepresentationBounds H O.toSubring) (h : SurjectiveParabolicLieEndomorphism H.L g) (e : g * g' = 1) (u : GeneratedFunctionAlgebra O g) : GeneratedFunctionAlgebra O g' := by
  obtain ⟨κ, k⟩ := ((isUnit_iff_isUnit_det _).2 γ.scaled_mul_mem_filtration).exists_left_inv
  have k' : κ.map O.toSubring.subtype * scaled_mul_mem_filtration H.L F = 1 := by
    rw [← RankedValueSpace.BoundedLieFiltration.map_scaled_matrix O.toSubring.subtype, ← Matrix.map_mul, k]; exact map_one O.toSubring.subtype.mapMatrix
  rw [← one_mul g', ← k', ← h.scaled_mul_mem_filtration e, mul_assoc, mul_assoc, e, mul_one]
  exact GeneratedFunctionAlgebra.mul (fun i j => (κ i j).2) (GeneratedFunctionAlgebra.mul (fun i j => u j i) fun i j => intCast_mem O _)
theorem parabolic_conjugation_integrality (γ : SeparatedWeightBounds H O.toSubring) (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (h : SurjectiveParabolicLieEndomorphism H.L A) (e : A * A' = 1) (hk : g' ∈ G H ⊤ ⊤) (ia : GeneratedFunctionAlgebra O g)
    (e1 : A = g * g') (h1 : GeneratedFunctionAlgebra O (A * IsScaledOrthogonalProjection F H μ 1 * A')) (h2 : GeneratedFunctionAlgebra O (A * IsScaledOrthogonalProjection F H (-μ) 1 * A')) :
    ∃ m m', SurjectiveParabolicLieEndomorphism H.L m' ∧ m' * m = 1 ∧ m' ∈ HomogeneousMonomialCircuit H F (homogeneous_pullback_vanishing ⊤ μ) ∧ GeneratedFunctionAlgebra O (A * m) ∧ GeneratedFunctionAlgebra O (m' * A') := by
  have δ := (γ.map O.toSubring.subtype).toPairedRepresentationBounds
  have hP : ∀ j, GeneratedFunctionAlgebra O (A * IsScaledOrthogonalProjection F H μ (H.wt j ⬝ᵥ μ) * A') := fun j => by
    have := abs_le.1 (w j)
    obtain q | q | q : H.wt j ⬝ᵥ μ = 1 ∨ H.wt j ⬝ᵥ μ = -1 ∨ H.wt j ⬝ᵥ μ = 0 := by omega
    · rwa [q]
    · simpa only [q, IsScaledOrthogonalProjection, dotProduct_neg, neg_eq_iff_eq_neg] using h2
    · have := (exists_bounded_weight_map.fg_adjoin_and_is_transcendence_basis h1).fg_adjoin_and_is_transcendence_basis h2
      rw [← e, ← sub_mul, ← sub_mul, ← mul_one_sub, ← mul_sub, IsScaledOrthogonalProjection, IsScaledOrthogonalProjection, ← diagonal_one, diagonal_sub, diagonal_sub] at this
      convert this using 3
      refine congrArg diagonal (funext fun i => ?_)
      have := abs_le.1 (w i)
      rw [q, dotProduct_neg]
      split_ifs <;> first | omega | simp
  obtain ⟨ρ, tendsto_inv_pow_at_top_zero, r1, -⟩ := γ.exists_uniformization_lattice.refine μ
  obtain ⟨k', hk', transfer_of_algebraic_independent_images, -⟩ := δ.exists_right_inverse_mem hk
  obtain ⟨u, hu, t, ht, k₀, hk₀, rfl⟩ := γ.exists_adjoint_orbit_coordinates (μ := ρ) (fun i a _ => tendsto_inv_pow_at_top_zero i a) hk'
  have z : ∀ v ∈ homogeneous_pullback_vanishing ⊤ μ, v ∈ (⊤ : IntegralLieBracketBasis l) ∧ v ⬝ᵥ μ = 0 := fun v => binary_lie_comparison_property.mem_orthogonal_top_iff.1
  obtain ⟨m, hm, N, hN, e2⟩ := δ.exists_group_unit_factorization z (mul_mem (δ.weight_subgroup_le_theta z (fun v a b => binary_lie_comparison_property.mem_orthogonal_top_iff.2 ⟨a, b⟩) r1 hu) (δ.mem_theta_of_mem_group z (mem_group_of_mem_torus ht)))
  obtain ⟨k₁, hk₁, shifted_commutator_sandwich_eq_zero, -⟩ := δ.exists_right_inverse_mem hk₀
  obtain ⟨m', hm', m1, dot_product_singleton_words⟩ := δ.exists_right_inverse_mem hm
  have b : GeneratedFunctionAlgebra O (A * (m * N)) := by
    rw [← e2, e1, mul_assoc, ← mul_one (u * t), ← shifted_commutator_sandwich_eq_zero, ← mul_assoc (u * t), ← mul_assoc g', transfer_of_algebraic_independent_images, one_mul]
    exact ia.mul (matrix_entry_mem_1 γ.two hk₁)
  have c1 : ∀ s, IsScaledOrthogonalProjection F H μ s * m = m * IsScaledOrthogonalProjection F H μ s := fun s => Matrix.ext fun i j => by
    rw [IsScaledOrthogonalProjection, mul_diagonal, diagonal_mul, mul_comm]
    by_cases c : H.wt i - H.wt j ∈ homogeneous_pullback_vanishing ⊤ μ
    · rw [sub_eq_zero.1 ((sub_dotProduct _ _ _).symm.trans (z _ c).2)]
    · rw [binary_lie_comparison_property.mem_homogeneous_monomial_circuit_1 hm i j c, zero_mul, zero_mul]
  have ist_101 : GeneratedFunctionAlgebra O (A * m) := fun i j => by
    have := (hP j).mul b i j
    rw [mul_assoc, ← mul_assoc A', mul_eq_one_comm.1 e, one_mul, mul_assoc, ← mul_assoc _ m, c1, mul_assoc, ← mul_assoc,
      Matrix.mul_apply] at this
    rw [← mul_one (A * m), Matrix.mul_apply]
    convert this using 3 with s
    rw [IsScaledOrthogonalProjection, diagonal_mul]
    split_ifs with c
    · rw [one_mul, eq_comm, ← sub_eq_zero]
      exact (δ.padic_subfield_iff_matrix_identities.1 hN).2 s j fun q => by have := q.2; rw [sub_dotProduct, c] at this; omega
    · rw [zero_mul]
      exact one_apply_ne fun q => c (q ▸ rfl)
  exact ⟨m, m', (δ.generated_le_weight_submonoid hm').1, dot_product_singleton_words, binary_lie_comparison_property.mem_homogeneous_monomial_circuit_1 hm', ist_101, generated_algebra_of_right_inverse γ.toPairedRepresentationBounds (h.mul (δ.generated_le_weight_submonoid hm).1) (binary_lie_comparison_property.mul_reverse_mul_eq_one e m1) ist_101⟩
def finite_family_space : Prop := RankedValueSpace.uniform_paired_coordinate_condition fun p n _ H μ _ _ => ∀ (F : Type) [Field F] (O : ValuationSubring F),
  (∀ d : ℕ, d.Coprime p → IsUnit (d : O.toSubring)) → PairedRepresentationBounds H O.toSubring ∧ ∀ A A' : transform_compatible n F, SurjectiveParabolicLieEndomorphism H.L A → A * A' = 1 →
    GeneratedFunctionAlgebra O (A * IsScaledOrthogonalProjection F H μ 1 * A') → GeneratedFunctionAlgebra O (A * IsScaledOrthogonalProjection F H (-μ) 1 * A') →
    ∃ m m', SurjectiveParabolicLieEndomorphism H.L m' ∧ m' * m = 1 ∧ m' ∈ HomogeneousMonomialCircuit H F (homogeneous_pullback_vanishing ⊤ μ) ∧ GeneratedFunctionAlgebra O (A * m) ∧ GeneratedFunctionAlgebra O (m' * A')
theorem bounded_analytic_chart_of_prime : finite_family_space := fun n l H σ => by
  obtain ⟨c, c0, h⟩ := zilber_pink_height_bound_holds_2 n l H σ
  obtain ⟨c', h'⟩ := binary_lie_comparison_property.auxiliary_family_mono σ
  obtain ⟨𝒟, -, h⟩ := h ⊤
  refine ⟨c + c', by omega, fun _ p μ hp k w F _ O u => ?_⟩
  have v : ∀ c < p, IsUnit (c.factorial : O.toSubring) := fun c k => u _ (hp.coprime_factorial_of_lt k).symm
  have γ := h' c' le_rfl _ (v c' (by omega))
  obtain ⟨r, m, q⟩ := binary_lie_comparison_property.exists_mul_eq_one_of_is_unit (v c (by omega))
  replace q : r * c.factorial = 1 := by simpa [mul_comm] using q
  refine ⟨γ.toPairedRepresentationBounds, fun A A' a e => ?_⟩
  obtain ⟨δ, ⟨-, k, hk, s⟩, -⟩ := (h F ⟨r, trivial, q⟩ A).1 ⟨⟨⟨A, A', e, mul_eq_one_comm.1 e⟩, rfl⟩, a⟩
  exact parabolic_conjugation_integrality γ w a e (canonical_order_change_frame (γ.map O.toSubring.subtype).two ▸ hk) (GeneratedFunctionAlgebra.smul (g := δ.map Int.cast) (fun _ _ => intCast_mem O _) m)
    (by rw [Matrix.smul_mul, ← s, smul_smul, q, one_smul])
theorem parabolic_automorphism_of_map_1 {R S : Type} [CommRing R] [CommRing S] {f : R →+* S} (group_action_of_lie_data : Function.Injective f) {M : transform_compatible n R}
    (h : SurjectiveParabolicLieEndomorphism H.L (f.mapMatrix M)) : SurjectiveParabolicLieEndomorphism H.L M :=
  bounded_ratio_multiplier_of_joint_hypotheses fun i => sub_eq_zero.1 (Matrix.map_injective group_action_of_lie_data (show f.mapMatrix _ = f.mapMatrix _ by rw [map_matrix_ad_difference, h, sub_self, map_zero]))

end finite_scale_index.period_coordinate_list.power_series_evaluation_condition

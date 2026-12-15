import P.PeriodUniformization_M31849
import P.ExistsGeometricBoundOfGenerators_M57893

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition.TwoPointTestFunction
open Matrix Filter
open L (SurjectiveParabolicLieEndomorphism mem_rat_span_iff_forall_linear mem_cell_iff_scaled_bounds matrix_to_derivation_polynomial)
open indexed_polynomial_row (SubmoduleLimitModel admissible_matrix_sequence)
open polynomial_differentiation_condition_1 (com_124)
section
variable {n : ℕ} {L : IntegralLieBracket n} {K K' : Type} [Field K] [Field K'] {g : GL (Fin n) K}
def mixed_monomial_coordinate {ι : Type} (R : Type) [CommRing R] (a : ι → ℤ) : ι → R := fun i => a i
theorem den {ι : Type} [Fintype ι] (x : ι → ℚ) : ∃ d : ℕ, 0 < d ∧ ∃ a : ι → ℤ, ∀ i, (a i : ℚ) = d * x i := by
  refine ⟨∏ i, (x i).den, Finset.prod_pos fun i _ => (x i).pos, ?_⟩
  have : ∀ i, ∃ a : ℤ, (a : ℚ) = (∏ i, (x i).den : ℕ) * x i := fun i => by
    obtain ⟨k, e⟩ := Finset.dvd_prod_of_mem (fun i => (x i).den) (Finset.mem_univ i)
    exact ⟨k * (x i).num, by rw [e]; push_cast; rw [← Rat.mul_den_eq_num]; ring⟩
  choose a h using this
  exact ⟨a, h⟩
theorem span_rat_image_le [CharZero K] {U : RootCorootAxioms n} {P : Submodule K (complex_coordinate_condition n K)} (h : ∀ a, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ U → mixed_monomial_coordinate K a ∈ P) :
    Submodule.span K ((fun x i => (x i : K)) '' (U : Set (complex_coordinate_condition n ℚ))) ≤ P := Submodule.span_le.2 (by
  rintro _ ⟨x, m, rfl⟩
  obtain ⟨d, d0, a, e⟩ := den x
  have e1 : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a = (d : ℚ) • x := funext e
  have e2 : mixed_monomial_coordinate K a = (d : K) • fun i => (x i : K) := funext fun i => by
    have := congrArg (Rat.cast : ℚ → K) (e i)
    simpa [mixed_monomial_coordinate] using this
  exact (P.smul_mem_iff (Nat.cast_ne_zero.2 d0.ne' : (d : K) ≠ 0)).1 (e2 ▸ h a (e1 ▸ U.smul_mem _ m)))
theorem linear_maps_equal_on_generators [CharZero K] {M : Type} [AddCommGroup M] [Module K M] (f f' : complex_coordinate_condition n K →ₗ[K] M) (h : ∀ a, f (mixed_monomial_coordinate K a) = f' (mixed_monomial_coordinate K a)) (x) :
    f x = f' x := span_rat_image_le (U := ⊤) (P := f.eqLocus f') (fun a _ => h a) (mem_rat_span_iff_forall_linear.2 fun _ => trivial)
theorem map_matrix_ad {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : complex_coordinate_condition n R) : ad L S (f ∘ x) = (ad L R x).map f := by
  ext i j; simp [ad, Matrix.sum_apply, map_sum]
theorem adjoint_integer_base_change (R : Type) [CommRing R] (a : complex_coordinate_condition n ℤ) : ad L R (mixed_monomial_coordinate R a) = finite_type_countable_fibre_relations R (ad L ℤ a) := map_matrix_ad (Int.castRingHom R) a
theorem map_int_matrix_mul_1 {a b c : Type} [Fintype b] (R : Type) [CommRing R] (A : Matrix a b ℤ) (B : Matrix b c ℤ) :
    finite_type_countable_fibre_relations R (A * B) = finite_type_countable_fibre_relations R A * finite_type_countable_fibre_relations R B := Matrix.map_mul (f := Int.castRingHom R)
theorem map_integral_matrix {a b : Type} (κ : K →+* K') (A : Matrix a b ℤ) : (finite_type_countable_fibre_relations K A).map κ = finite_type_countable_fibre_relations K' A := Matrix.ext fun _ _ => map_intCast κ _
theorem map_mul_vec_mixed_coordinates {a b : Type} [Fintype b] (κ : K →+* K') (A : Matrix a b K) (x : b → ℤ) : A.map κ *ᵥ mixed_monomial_coordinate K' x = κ ∘ (A *ᵥ mixed_monomial_coordinate K x) :=
  funext fun i => by simp [mulVec, dotProduct, map_sum, mixed_monomial_coordinate]
theorem matrix_action_intertwines_1 {a b : Type} [Fintype a] [Fintype b] (κ : K →+* K') {g' : Matrix a a K} {g : Matrix b b K} {A B : Matrix a b ℤ} {x}
    (e : (g' * finite_type_countable_fibre_relations K A) *ᵥ mixed_monomial_coordinate K x = (finite_type_countable_fibre_relations K B * g) *ᵥ mixed_monomial_coordinate K x) : g'.map κ *ᵥ finite_type_countable_fibre_relations K' A *ᵥ mixed_monomial_coordinate K' x = finite_type_countable_fibre_relations K' B *ᵥ g.map κ *ᵥ mixed_monomial_coordinate K' x := by
  rw [mulVec_mulVec, mulVec_mulVec, ← map_integral_matrix κ A, ← map_integral_matrix κ B, ← Matrix.map_mul, ← Matrix.map_mul, map_mul_vec_mixed_coordinates, map_mul_vec_mixed_coordinates, e]
theorem bounded_ratio_multiplier_of_joint_hypotheses [CharZero K] {A : transform_compatible n K} (h : ∀ a, A * ad L K (mixed_monomial_coordinate K a) = ad L K (A *ᵥ mixed_monomial_coordinate K a) * A) : SurjectiveParabolicLieEndomorphism L A :=
  linear_maps_equal_on_generators (LinearMap.mulLeft K A ∘ₗ matrix_to_derivation_polynomial L K) (LinearMap.mulRight K A ∘ₗ matrix_to_derivation_polynomial L K ∘ₗ A.mulVecLin) h
theorem mem_common_denominator_of_commute [CharZero K] {A : transform_compatible n K} (h : ∀ a, A * finite_type_countable_fibre_relations K (ad L ℤ a) = finite_type_countable_fibre_relations K (ad L ℤ a) * A) : A ∈ exists_common_valuation_denominator L K :=
  linear_maps_equal_on_generators (LinearMap.mulLeft K A ∘ₗ matrix_to_derivation_polynomial L K) (LinearMap.mulRight K A ∘ₗ matrix_to_derivation_polynomial L K) fun a => by
    have := h a
    rwa [← adjoint_integer_base_change] at this
theorem mem_of_common_denominator [CharZero K] {P : Submodule K (transform_compatible n K)} (h : ∀ z : transform_compatible n ℤ, (∀ a, z * ad L ℤ a = ad L ℤ a * z) → finite_type_countable_fibre_relations K z ∈ P) :
    ∀ z ∈ exists_common_valuation_denominator L K, z ∈ P := fun z m => by
  classical
  have k : ∀ φ : K →ₗ[ℚ] ℚ, (z.map fun t => (φ t : K)) ∈ P := fun φ => by
    obtain ⟨d, d0, w, e⟩ := den fun p : Fin n × Fin n => φ (z p.1 p.2)
    have s : ∀ (x : K) (m : ℤ), φ (m * x) = m * φ x := fun x m => by rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
    have := h (of fun i j => w (i, j)) fun a => Matrix.ext fun i j => by
      have := congrArg (fun t => (d : ℚ) * φ t) (congrFun₂ (m (mixed_monomial_coordinate K a)) i j)
      simp only [adjoint_integer_base_change, Matrix.mul_apply, map_sum, finite_type_countable_fibre_relations, Matrix.map_apply, mul_comm (z i _), s, Finset.mul_sum] at this
      apply Int.cast_injective (α := ℚ)
      simp only [Matrix.mul_apply, of_apply, Int.cast_sum, Int.cast_mul, e]
      convert this using 2 <;> ring
    rw [show finite_type_countable_fibre_relations K (of fun i j => w (i, j)) = (d : K) • z.map fun t => (φ t : K) from Matrix.ext fun i j => by
      simpa [finite_type_countable_fibre_relations] using congrArg (Rat.cast : ℚ → K) (e (i, j))] at this
    exact (P.smul_mem_iff (Nat.cast_ne_zero.2 d0.ne' : (d : K) ≠ 0)).1 this
  have b := Module.Basis.ofVectorSpace ℚ K
  have e : z = ∑ k ∈ Finset.univ.biUnion fun p : Fin n × Fin n => (b.repr (z p.1 p.2)).support,
      b k • z.map fun t => (b.coord k t : K) := Matrix.ext fun i j =>
    (b.linearCombination_repr (z i j)).symm.trans ((Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem
      (fun p : Fin n × Fin n => (b.repr (z p.1 p.2)).support) (Finset.mem_univ (i, j))) _ fun _ _ => by simp).trans
        (by simp [Matrix.sum_apply, Rat.smul_def, mul_comm]))
  rw [e]
  exact sum_mem fun i _ => P.smul_mem _ (k _)
theorem commutes_with_every_central_element [CharZero K] {A : transform_compatible n K} (h : ∀ z : transform_compatible n ℤ, (∀ a, z * ad L ℤ a = ad L ℤ a * z) → finite_type_countable_fibre_relations K z * A = A * finite_type_countable_fibre_relations K z) :
    ∀ z ∈ exists_common_valuation_denominator L K, z * A = A * z := mem_of_common_denominator (P := (LinearMap.mulRight K A).eqLocus (LinearMap.mulLeft K A)) h
theorem mem_centralizer_pair_iff {S : Set (transform_compatible n K)} : g ∈ smooth_mollifier_commutator_deriv_bound S ↔ ∀ z ∈ S, z * g.1 = g.1 * z :=
  ⟨fun h => h.1, fun h => ⟨h, fun z m => Commute.units_inv_right (h z m)⟩⟩
theorem mem_iff_fixed {x : complex_coordinate_condition n K} : g ∈ projection_sum_smul_eq_self x ↔ g.1 *ᵥ x = x :=
  ⟨fun h => h.1, fun h => ⟨h, show g⁻¹.1 *ᵥ x = x by conv_lhs => rw [← h, mulVec_mulVec, Units.inv_mul, one_mulVec]⟩⟩
theorem mem_weight_space_iff : g ∈ G L K ↔ SurjectiveParabolicLieEndomorphism L g.1 ∧ ∀ z ∈ exists_common_valuation_denominator L K, z * g.1 = g.1 * z :=
  ⟨fun h => ⟨h.1.1, h.2.1⟩, fun h => ⟨⟨h.1, h.1.exi_104 g.mul_inv⟩, mem_centralizer_pair_iff.2 h.2⟩⟩
theorem map_mem_generated_group [CharZero K] [CharZero K'] (κ : K →+* K') (h : g ∈ G L K) : GeneralLinearGroup.map κ g ∈ G L K' := by
  refine mem_weight_space_iff.2 ⟨bounded_ratio_multiplier_of_joint_hypotheses (A := g.1.map κ) fun a => ?_, commutes_with_every_central_element (A := g.1.map κ) fun z m => ?_⟩
  · rw [map_mul_vec_mixed_coordinates, map_matrix_ad, adjoint_integer_base_change, ← map_integral_matrix κ, ← Matrix.map_mul, ← Matrix.map_mul, ← adjoint_integer_base_change, (mem_weight_space_iff.1 h).1]
  · rw [← map_integral_matrix κ, ← Matrix.map_mul, ← Matrix.map_mul, (mem_weight_space_iff.1 h).2 _ (mem_common_denominator_of_commute fun a => by rw [← map_int_matrix_mul_1, ← map_int_matrix_mul_1, m])]
theorem separating_coordinates_sub_one_1 {v : Val K} {A : transform_compatible n K} (h : SeparatingLevelCoordinates v 1 A) : SeparatingLevelCoordinates v 1 (A - 1) := by
  rw [sub_eq_add_neg]
  exact h.add fun i j => (v.ν.map_neg _).trans_le (separating_identity i j)
end

section
variable {l : ℕ} [Fact l.Prime] {x y : ℚ_[l]} {u w : ℕ → ℤ} {a b c : Type}
theorem faithful_killing_representation {N : ℕ} {z : ℤ} (h : (N : ℤ) ∣ z) : ‖(z : ℚ_[l])‖ ≤ ‖(N : ℚ_[l])‖ := by
  obtain ⟨k, rfl⟩ := h
  push_cast
  exact (norm_mul _ _).trans_le (mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ k))
theorem analytic_bound_of_arithmetic_data {ε : ℝ} (h : 0 < ε) : ∃ N : ℕ, 0 < N ∧ ‖(N : ℚ_[l])‖ < ε := by
  obtain ⟨k, e⟩ := exists_pow_lt_of_lt_one h (Padic.norm_p_lt_one (p := l))
  exact ⟨l ^ k, pow_pos (Fact.out : l.Prime).pos k, by rwa [Nat.cast_pow, norm_pow]⟩
theorem norm_add_le_of_ultrametric {r : ℝ} {z : ℚ_[l]} (h : ‖x‖ ≤ r) (h' : ‖y‖ ≤ r) (e : z = x + y) : ‖z‖ ≤ r :=
  e ▸ (IsUltrametricDist.norm_add_le_max x y).trans (max_le h h')
def exists_ball_eventually_regular (x : ℚ_[l]) (u : ℕ → ℤ) : Prop := ∀ N : ℕ, 0 < N → ‖x - u N‖ ≤ ‖(N : ℚ_[l])‖
theorem exists_ball_eventually_regular.symplectic_similitude_restriction (h : exists_ball_eventually_regular x u) (e : ∀ N : ℕ, 0 < N → (N : ℤ) ∣ u N - w N) : exists_ball_eventually_regular x w := fun N p =>
  norm_add_le_of_ultrametric (h N p) (faithful_killing_representation (e N p)) (by push_cast; ring)
theorem exists_ball_eventually_regular.eq (h : exists_ball_eventually_regular x u) (h' : exists_ball_eventually_regular y w) (e : ∀ N : ℕ, 0 < N → (N : ℤ) ∣ u N - w N) : x = y := by
  by_contra d
  obtain ⟨N, p, q⟩ := analytic_bound_of_arithmetic_data (l := l) (norm_pos_iff.2 (sub_ne_zero.2 d))
  exact q.not_ge (norm_add_le_of_ultrametric (h.symplectic_similitude_restriction e N p) ((norm_neg _).trans_le (h' N p)) (by ring))
theorem exists_ball_eventually_regular.tendsto_of_flat_valuation_transfer (h : exists_ball_eventually_regular x u) : ‖x‖ ≤ 1 :=
  norm_add_le_of_ultrametric ((h 1 one_pos).trans (by simp)) (IsUltrametricDist.norm_intCast_le_one _ (u 1)) (by ring)
theorem padic_int_cast_regular (z : ℤ) : exists_ball_eventually_regular (z : ℚ_[l]) fun _ => z := fun N _ => by simp
theorem exists_ball_eventually_regular.mul (h : exists_ball_eventually_regular x u) (h' : exists_ball_eventually_regular y w) : exists_ball_eventually_regular (x * y) fun N => u N * w N := fun N p =>
  norm_add_le_of_ultrametric (x := x * (y - (w N : ℚ_[l]))) (y := (x - (u N : ℚ_[l])) * (w N : ℚ_[l]))
    ((norm_mul _ _).trans_le ((mul_le_of_le_one_left (norm_nonneg _) h.tendsto_of_flat_valuation_transfer).trans (h' N p)))
    ((norm_mul _ _).trans_le ((mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _)).trans (h N p)))
    (by push_cast; ring)
theorem exists_ball_eventually_regular.pol_100 [Fintype a] {x : a → ℚ_[l]} {u : a → ℕ → ℤ} (h : ∀ i, exists_ball_eventually_regular (x i) (u i)) : exists_ball_eventually_regular (∑ i, x i) fun N => ∑ i, u i N := fun N p => by
  rw [Int.cast_sum, ← Finset.sum_sub_distrib]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => h i N p
theorem exists_padic_limit_of_cauchy (h : ∀ N : ℕ, 0 < N → ∀ N' : ℕ, N' ∣ N → (N' : ℤ) ∣ u N' - u N) : ∃ x : ℚ_[l], exists_ball_eventually_regular x u := by
  have k : ∀ N : ℕ, 0 < N → ∀ k ≥ N, ‖(u k.factorial : ℚ_[l]) - u N‖ ≤ ‖(N : ℚ_[l])‖ := fun N p k q => by
    rw [norm_sub_rev, ← Int.cast_sub]
    exact faithful_killing_representation (h _ k.factorial_pos N (Nat.dvd_factorial p q))
  obtain ⟨x, t⟩ := cauchySeq_tendsto_of_complete (u := fun k : ℕ => (u k.factorial : ℚ_[l])) (Metric.cauchySeq_iff.2 fun ε e => by
    obtain ⟨N, p, q⟩ := analytic_bound_of_arithmetic_data (l := l) e
    refine ⟨N, fun i hi j hj => lt_of_le_of_lt ?_ q⟩
    rw [dist_eq_norm]
    exact norm_add_le_of_ultrametric (k N p i hi) ((norm_neg _).trans_le (k N p j hj)) (by ring))
  exact ⟨x, fun N p => le_of_tendsto (t.sub_const _).norm (eventually_atTop.2 ⟨N, k N p⟩)⟩
def TorsionActionCompatibility (x : a → ℚ_[l]) (u : ℕ → a → ℤ) : Prop := ∀ i, exists_ball_eventually_regular (x i) fun N => u N i
def fin_100 (A : Matrix a b ℚ_[l]) (u : ℕ → Matrix a b ℤ) : Prop := ∀ i j, exists_ball_eventually_regular (A i j) fun N => u N i j
theorem integer_matrix_coefficient_compatibility (A : Matrix a b ℤ) : fin_100 (finite_type_countable_fibre_relations ℚ_[l] A) fun _ => A := fun _ _ => padic_int_cast_regular _
variable {A A' : Matrix a b ℚ_[l]} {s s' : ℕ → Matrix a b ℤ}
theorem fin_100.eq (h : fin_100 A s) (h' : fin_100 A' s') (e : ∀ N : ℕ, 0 < N → ∀ i j, (N : ℤ) ∣ (s N - s' N) i j) : A = A' :=
  Matrix.ext fun i j => (h i j).eq (h' i j) fun N p => e N p i j
theorem fin_100.mul [Fintype b] {B : Matrix b c ℚ_[l]} {t} (h : fin_100 A s) (h' : fin_100 B t) : fin_100 (A * B) fun N => s N * t N :=
  fun i j => exists_ball_eventually_regular.pol_100 fun k => (h i k).mul (h' k j)
theorem fin_100.exi_110 [Fintype b] (h : fin_100 A s) (z : b → ℤ) : TorsionActionCompatibility (A *ᵥ mixed_monomial_coordinate _ z) fun N => s N *ᵥ z :=
  fun i => exists_ball_eventually_regular.pol_100 fun k => (h i k).mul (padic_int_cast_regular (z k))
theorem TorsionActionCompatibility.ad {n : ℕ} (L : IntegralLieBracket n) {x : complex_coordinate_condition n ℚ_[l]} {u} (h : TorsionActionCompatibility x u) : fin_100 (ad L _ x) fun N => ad L ℤ (u N) := fun i j => by
  simp only [finite_scale_index.ad, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Int.cast_id]
  exact exists_ball_eventually_regular.pol_100 fun k => (h k).mul (padic_int_cast_regular _)
end

variable {D D' : IsHypersurfacePresentation} {Γ : Type} [Group Γ] {ρ : Γ → ℕ → transform_compatible D.n ℤ} {ρ' : Γ → ℕ → transform_compatible D'.n ℤ} {l : ℕ} [Fact l.Prime]
  {ϱ : Γ →* rational_transform_condition_1 D.n l} {h_loc_11591 : Γ →* rational_transform_condition_1 D'.n l}
theorem ex (l : ℕ) [Fact l.Prime] (h : SubmoduleLimitModel D ρ) : ∃ ϱ : Γ →* rational_transform_condition_1 D.n l, LieStructureConstants ρ ϱ := by
  have : ∀ g i j, ∃ x : ℚ_[l], exists_ball_eventually_regular x fun N => ρ g N i j := fun g i j => exists_padic_limit_of_cauchy fun N p N' q => ((h g).2 N p).2.1 N' q i j
  choose m₀ hm₀ using this
  obtain ⟨m, hm⟩ : ∃ m : Γ → transform_compatible D.n ℚ_[l], ∀ g, fin_100 (m g) (ρ g) := ⟨m₀, hm₀⟩
  have o : finite_type_countable_fibre_relations ℚ_[l] (1 : transform_compatible D.n ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  let f : Γ →* transform_compatible D.n ℚ_[l] := ⟨⟨m, ((hm 1).eq (integer_matrix_coefficient_compatibility 1) fun N p => ((h 1).2 N p).1).trans o⟩,
    fun g g' => (hm _).eq ((hm g).mul (hm g')) fun N p => ((h g).2 N p).2.2.1 g'⟩
  have k : ∀ g, SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) 1 (m g) ∧ SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) |‖(3 : ℚ_[l])‖| (m g - 1) := fun g => ⟨fun i j => (hm g i j).tendsto_of_flat_valuation_transfer, fun i j => by
    rw [abs_norm, ← o]
    exact (norm_add_le_of_ultrametric (hm g i j 3 three_pos) (faithful_killing_representation ((h g).1 i j)) (by
      simp only [finite_type_countable_fibre_relations, Matrix.sub_apply, Matrix.map_apply, Int.cast_sub]; ring)).trans_eq (by simp)⟩
  refine ⟨f.toHomUnits, fun g => ⟨⟨mem_weight_space_iff.2 ⟨bounded_ratio_multiplier_of_joint_hypotheses (A := m g) fun a => ?_, commutes_with_every_central_element (A := m g) fun z q => ?_⟩, k g, k g⁻¹⟩,
    fun N p i j => hm g i j N p⟩⟩
  · rw [adjoint_integer_base_change]
    exact ((hm g).mul (integer_matrix_coefficient_compatibility _)).eq ((((hm g).exi_110 a).ad D.L).mul (hm g)) fun N p => ((h g).2 N p).2.2.2.1 a
  · exact (((hm g).mul (integer_matrix_coefficient_compatibility z)).eq ((integer_matrix_coefficient_compatibility z).mul (hm g)) fun N p => ((h g).2 N p).2.2.2.2 z fun a _ =>
      ⟨trivial, fun b _ => by rw [mulVec_mulVec, q, mulVec_mulVec]⟩).symm
variable (h : LieStructureConstants ρ ϱ) (v : PadicComplexValuation l) (g : Γ) {U : RootCorootAxioms D.n}
include h
theorem valuation_matrix_aeval : fin_100 (ϱ g).1 (ρ g) := fun i j N p => (h g).2 N p i j
theorem int : SeparatingLevelCoordinates v.toVal 1 (bounded_analytic_chart_of_prime v (ϱ g)).1 := fun i j => (v.nm _).trans_le (valuation_matrix_aeval h g i j).tendsto_of_flat_valuation_transfer
theorem exists_bounded_integer_kernel_generators : bounded_analytic_chart_of_prime v (ϱ g) ∈ bounded_linear_family D.L v.toVal 1 := by
  have k : ∀ g, SeparatingLevelCoordinates v.toVal 1 (bounded_analytic_chart_of_prime v (ϱ g)).1 ∧ SeparatingLevelCoordinates v.toVal |1| ((bounded_analytic_chart_of_prime v (ϱ g)).1 - 1) := fun g =>
    ⟨int h v g, by rw [abs_one]; exact separating_coordinates_sub_one_1 (int h v g)⟩
  have := k g⁻¹
  rw [map_inv, map_inv] at this
  exact ⟨map_mem_generated_group v.κ (h g).1.1, k g, this⟩
theorem exists_base_coordinates_of_galois_stable_line (f : admissible_matrix_sequence U (ρ g)) : ∀ a ∈ exists_uniform_bound_of_small_sq_integral U, (bounded_analytic_chart_of_prime v (ϱ g)).1 *ᵥ a = a :=
  span_rat_image_le (K := ℂ) (P := (bounded_analytic_chart_of_prime v (ϱ g)).1.mulVecLin.eqLocus LinearMap.id) fun a m => (map_mul_vec_mixed_coordinates v.κ (ϱ g).1 a).trans (funext fun i =>
    (congrArg v.κ (((valuation_matrix_aeval h g).exi_110 a i).eq (padic_int_cast_regular (a i)) fun N p => f N p a m i)).trans (map_intCast _ _))
theorem operator_relations_of_anticommutation (f : FinitePrefixPermutation (ρ g) U U) : ∀ a ∈ exists_uniform_bound_of_small_sq_integral U, (bounded_analytic_chart_of_prime v (ϱ g)).1 *ᵥ a ∈ exists_uniform_bound_of_small_sq_integral U :=
  span_rat_image_le (K := ℂ) (P := (exists_uniform_bound_of_small_sq_integral U).comap (bounded_analytic_chart_of_prime v (ϱ g)).1.mulVecLin) fun a m => by
    have k : (ϱ g).1 *ᵥ mixed_monomial_coordinate _ a ∈ Submodule.span ℚ_[l] ((fun x i => (x i : ℚ_[l])) '' (U : Set (complex_coordinate_condition D.n ℚ))) := by
      refine (Submodule.closed_of_finiteDimensional _).closure_subset (Metric.mem_closure_iff.2 fun ε e => ?_)
      obtain ⟨N, p, q⟩ := analytic_bound_of_arithmetic_data (l := l) e
      obtain ⟨b, evr_100, blm_100⟩ := f N p a m
      refine ⟨_, Submodule.subset_span ⟨prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b, evr_100, rfl⟩, (dist_pi_lt_iff e).2 fun i => lt_of_le_of_lt ?_ q⟩
      rw [dist_eq_norm]
      exact norm_add_le_of_ultrametric ((valuation_matrix_aeval h g).exi_110 a i N p) (faithful_killing_representation (blm_100 i)) (by simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero])
    show (ϱ g).1.map v.κ *ᵥ mixed_monomial_coordinate ℂ a ∈ exists_uniform_bound_of_small_sq_integral U
    rw [map_mul_vec_mixed_coordinates]
    exact mem_cell_iff_scaled_bounds.2 fun φ => mem_rat_span_iff_forall_linear.1 k (φ.comp v.κ.toRatAlgHom.toLinearMap)
theorem transcendence_basis_specialization_step (h' : LieStructureConstants ρ' h_loc_11591) {β} (f : fib_100.root_coroot_transform_condition (ρ g) (ρ' g) U β β) :
    ∀ a ∈ exists_uniform_bound_of_small_sq_integral U, (bounded_analytic_chart_of_prime v (h_loc_11591 g)).1 *ᵥ com_124 β *ᵥ a = com_124 β *ᵥ (bounded_analytic_chart_of_prime v (ϱ g)).1 *ᵥ a := by
  obtain ⟨d, A, B, d0, a1, evr_100, f⟩ := f
  have k : ∀ A : Matrix _ _ ℤ, A.map (Int.cast : ℤ → ℚ) = (d : ℚ) • β → finite_type_countable_fibre_relations ℂ A = (d : ℂ) • com_124 β := fun A e =>
    Matrix.ext fun i j => by simpa [finite_type_countable_fibre_relations, com_124] using congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ e i j)
  refine span_rat_image_le (K := ℂ) (P := ((bounded_analytic_chart_of_prime v (h_loc_11591 g)).1.mulVecLin ∘ₗ (com_124 β).mulVecLin).eqLocus
    ((com_124 β).mulVecLin ∘ₗ (bounded_analytic_chart_of_prime v (ϱ g)).1.mulVecLin)) fun a m => ?_
  have e : ((h_loc_11591 g).1 * finite_type_countable_fibre_relations _ A) *ᵥ mixed_monomial_coordinate _ a = (finite_type_countable_fibre_relations _ B * (ϱ g).1) *ᵥ mixed_monomial_coordinate ℚ_[l] a := funext fun i =>
    (((valuation_matrix_aeval h' g).mul (integer_matrix_coefficient_compatibility A)).exi_110 a i).eq (((integer_matrix_coefficient_compatibility B).mul (valuation_matrix_aeval h g)).exi_110 a i) fun N p => by
      have := f N p a m i
      rwa [sub_mulVec] at this
  have e' := matrix_action_intertwines_1 v.κ e
  rw [k A a1, k B evr_100, smul_mulVec, smul_mulVec, mulVec_smul] at e'
  exact smul_right_injective _ (Nat.cast_ne_zero.2 d0.ne' : (d : ℂ) ≠ 0) e'
omit h
theorem uniform_bound_of_projective_generators : paired_orbit_test_and_nontriviality := fun _ _ _ _ l _ v r => (ex l r).imp fun _ h => ⟨h, fun g => ⟨exists_bounded_integer_kernel_generators h v g, fun _ =>
  ⟨fun f a m => mem_iff_fixed.2 (exists_base_coordinates_of_galois_stable_line h v g f a m), operator_relations_of_anticommutation h v g, fun _ _ _ _ h' f => transcendence_basis_specialization_step h v g h' f⟩⟩⟩
end finite_scale_index.finitary_prime_condition.TwoPointTestFunction

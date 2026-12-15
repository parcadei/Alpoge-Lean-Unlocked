import Mathlib
import P.PadicComplexValuation_M53575
import P.EtaleSolutionProductRatio_M62636
import P.ScaledMulMemFiltration_M32929
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.indexed_polynomial_row
open Matrix Filter Topology IsUltrametricDist
open finite_scale_index.E (rational_matrix_point_condition)

section Exp
variable {l : ℕ} [Fact l.Prime] {n : ℕ}
open finite_scale_index.E.comm_ring_condition

abbrev prime_radius (l : ℕ) [Fact l.Prime] : ℝ := ‖(l : ℚ_[l])‖

theorem prime_radius_pos : 0 < prime_radius l := tendsto_inv_pow_at_top_zero
theorem prime_radius_lt_one : prime_radius l < 1 := intertwine_and_conjugate_hom

theorem prime_radius_pow_le_norm_factorial (k : ℕ) : prime_radius l ^ k ≤ ‖((k.factorial : ℕ) : ℚ_[l])‖ := by
  by_contra h
  push_neg at h
  have e : prime_radius l = (l : ℝ)⁻¹ := Padic.norm_p
  have hρ : prime_radius l ^ k = (l : ℝ) ^ (-(k : ℤ)) := by rw [e, _root_.zpow_neg, zpow_natCast, inv_pow]
  have h' : ‖((k.factorial : ℤ) : ℚ_[l])‖ < (l : ℝ) ^ (-(k : ℤ)) := by rw [← hρ]; exact_mod_cast h
  have h2 := (Padic.norm_lt_pow_iff_norm_le_pow_sub_one _ _).1 h'
  have h3 : ‖((k.factorial : ℤ) : ℚ_[l])‖ ≤ (l : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
    convert h2 using 2; push_cast; ring
  have h4 := (Padic.norm_int_le_pow_iff_dvd _ _).1 h3
  have h5 : l ^ (k + 1) ∣ k.factorial := by exact_mod_cast h4
  have abv_100 := (padicValNat_dvd_iff_le (Nat.factorial_ne_zero k)).1 h5
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp at abv_100
  · have := padicValNat_factorial_lt_of_ne_zero (p := l) hk.ne'
    omega

def padic_matrix_approximation (A : transform_compatible n ℚ_[l]) (k : ℕ) : transform_compatible n ℚ_[l] := ((k.factorial : ℚ_[l]))⁻¹ • A ^ k
def padic_matrix_transform (A : transform_compatible n ℚ_[l]) : transform_compatible n ℚ_[l] := ∑' k, padic_matrix_approximation A k

theorem norm_one_le_one : ‖(1 : transform_compatible n ℚ_[l])‖ ≤ 1 :=
  (padic_inv_norm_le_of_dvd zero_le_one).2 fun i j => by
    rw [Matrix.one_apply]; split_ifs <;> simp

theorem norm_matrix_pow_le (A : transform_compatible n ℚ_[l]) (k : ℕ) : ‖A ^ k‖ ≤ ‖A‖ ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [pow_zero, pow_zero]; exact norm_one_le_one
  · exact norm_pow_le' A hk

theorem norm_padic_approximation_le (A : transform_compatible n ℚ_[l]) (k : ℕ) : ‖padic_matrix_approximation A k‖ ≤ (prime_radius l)⁻¹ ^ k * ‖A‖ ^ k := by
  unfold padic_matrix_approximation
  rw [norm_smul, norm_inv]
  refine mul_le_mul ?_ (norm_matrix_pow_le A k) (norm_nonneg _) (by positivity)
  rw [inv_pow]
  exact inv_anti₀ (pow_pos prime_radius_pos k) (prime_radius_pow_le_norm_factorial k)

theorem norm_approximation_le_radius_pow {A : transform_compatible n ℚ_[l]} (h : ‖A‖ ≤ prime_radius l ^ 2) (k : ℕ) : ‖padic_matrix_approximation A k‖ ≤ prime_radius l ^ k := by
  refine (norm_padic_approximation_le A k).trans ?_
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ k
  rw [inv_mul_le_iff₀ prime_radius_pos, ← sq]
  exact h

theorem summable_norm_padic_approximation {A : transform_compatible n ℚ_[l]} (h : ‖A‖ ≤ prime_radius l ^ 2) : Summable fun k => ‖padic_matrix_approximation A k‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_approximation_le_radius_pow h) (summable_geometric_of_lt_one prime_radius_pos.le prime_radius_lt_one)

theorem summable_padic_matrix_series {A : transform_compatible n ℚ_[l]} (h : ‖A‖ ≤ prime_radius l ^ 2) : Summable (padic_matrix_approximation A) := (summable_norm_padic_approximation h).of_norm

theorem padic_norm_tsum_le {f : ℕ → transform_compatible n ℚ_[l]} (hf : Summable f) {C : ℝ} (hC : 0 ≤ C) (h : ∀ k, ‖f k‖ ≤ C) :
    ‖∑' k, f k‖ ≤ C :=
  le_of_tendsto' (hf.hasSum.tendsto_sum_nat).norm fun _ =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun k _ => h k

theorem padic_matrix_approximation_zero (A : transform_compatible n ℚ_[l]) : padic_matrix_approximation A 0 = 1 := by simp [padic_matrix_approximation]
theorem padic_approximation_one (A : transform_compatible n ℚ_[l]) : padic_matrix_approximation A 1 = A := by simp [padic_matrix_approximation]

theorem padic_transform_norm_le_one {A : transform_compatible n ℚ_[l]} (h : ‖A‖ ≤ prime_radius l ^ 2) : ‖padic_matrix_transform A‖ ≤ 1 :=
  padic_norm_tsum_le (summable_padic_matrix_series h) zero_le_one fun k => (norm_approximation_le_radius_pow h k).trans (pow_le_one₀ prime_radius_pos.le prime_radius_lt_one.le)

theorem matrix_transform_remainder_le {A : transform_compatible n ℚ_[l]} (h : ‖A‖ ≤ prime_radius l ^ 2) :
    ‖padic_matrix_transform A - 1 - A‖ ≤ (prime_radius l)⁻¹ ^ 2 * ‖A‖ ^ 2 := by
  have s := summable_padic_matrix_series h
  have e : padic_matrix_transform A - 1 - A = ∑' k, padic_matrix_approximation A (k + 2) := by
    rw [padic_matrix_transform, ← s.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one, padic_matrix_approximation_zero, padic_approximation_one]
    abel
  rw [e]
  have h1 : (prime_radius l)⁻¹ * ‖A‖ ≤ 1 := by
    rw [inv_mul_le_iff₀ prime_radius_pos, mul_one]
    exact h.trans (pow_le_of_le_one prime_radius_pos.le prime_radius_lt_one.le two_ne_zero)
  refine padic_norm_tsum_le ((summable_nat_add_iff 2).2 s) (by positivity) fun k => (norm_padic_approximation_le A (k + 2)).trans ?_
  calc (prime_radius l)⁻¹ ^ (k + 2) * ‖A‖ ^ (k + 2) = ((prime_radius l)⁻¹ * ‖A‖) ^ k * ((prime_radius l)⁻¹ ^ 2 * ‖A‖ ^ 2) := by ring
    _ ≤ 1 * ((prime_radius l)⁻¹ ^ 2 * ‖A‖ ^ 2) := by gcongr; exact pow_le_one₀ (by positivity) h1
    _ = _ := one_mul _

theorem inv_factorial_mul_choose_1 (p q : ℕ) : (((p + q).factorial : ℚ_[l]))⁻¹ * ((p + q).choose p : ℚ_[l]) =
    ((p.factorial : ℚ_[l]))⁻¹ * ((q.factorial : ℚ_[l]))⁻¹ := by
  have e : ((p + q).choose p : ℚ_[l]) * p.factorial * q.factorial = (p + q).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right p q)
    rw [Nat.add_sub_cancel_left] at this
    exact_mod_cast this
  have h1 : (p.factorial : ℚ_[l]) ≠ 0 := by exact_mod_cast p.factorial_ne_zero
  have h2 : (q.factorial : ℚ_[l]) ≠ 0 := by exact_mod_cast q.factorial_ne_zero
  have h3 : ((p + q).choose p : ℚ_[l]) ≠ 0 := by exact_mod_cast (Nat.choose_pos (Nat.le_add_right p q)).ne'
  rw [← e]; field_simp

theorem sum_matrix_terms_eq_term_add {A B : transform_compatible n ℚ_[l]} (c : Commute A B) (k : ℕ) :
    ∑ exists_coordinate_slice_degree_lt_three ∈ Finset.HasAntidiagonal.antidiagonal k, padic_matrix_approximation A exists_coordinate_slice_degree_lt_three.1 * padic_matrix_approximation B exists_coordinate_slice_degree_lt_three.2 = padic_matrix_approximation (A + B) k := by
  show _ = ((k.factorial : ℚ_[l]))⁻¹ • (A + B) ^ k
  rw [c.add_pow', Finset.smul_sum]
  refine Finset.sum_congr rfl fun exists_coordinate_slice_degree_lt_three hpq => ?_
  obtain ⟨p, q⟩ := exists_coordinate_slice_degree_lt_three
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpq
  simp only at hpq ⊢
  subst hpq
  simp only [padic_matrix_approximation]
  rw [smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℚ_[l], smul_smul, inv_factorial_mul_choose_1]

theorem padic_matrix_transform_mul {A B : transform_compatible n ℚ_[l]} (hA : ‖A‖ ≤ prime_radius l ^ 2) (hB : ‖B‖ ≤ prime_radius l ^ 2) (c : Commute A B) :
    padic_matrix_transform A * padic_matrix_transform B = padic_matrix_transform (A + B) := by
  show (∑' k, padic_matrix_approximation A k) * (∑' k, padic_matrix_approximation B k) = ∑' k, padic_matrix_approximation (A + B) k
  exact (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (summable_norm_padic_approximation hA) (summable_norm_padic_approximation hB)).trans
    (tsum_congr (sum_matrix_terms_eq_term_add c))

theorem padic_transform_zero : padic_matrix_transform (0 : transform_compatible n ℚ_[l]) = 1 := by
  rw [padic_matrix_transform, tsum_eq_single 0 fun k hk => by simp [padic_matrix_approximation, zero_pow hk], padic_matrix_approximation_zero]

theorem padic_transform_mul_neg {A : transform_compatible n ℚ_[l]} (h : ‖A‖ ≤ prime_radius l ^ 2) : padic_matrix_transform A * padic_matrix_transform (-A) = 1 := by
  rw [padic_matrix_transform_mul h (by rwa [norm_neg]) (Commute.refl A).neg_right, add_neg_cancel, padic_transform_zero]

def padic_adjoint_linear_map (L : IntegralLieBracket n) : complex_coordinate_condition n ℚ_[l] →ₗ[ℚ_[l]] transform_compatible n ℚ_[l] where
  toFun := ad L ℚ_[l]
  map_add' x y := by simp [ad, add_smul, Finset.sum_add_distrib]
  map_smul' a x := by simp [ad, Finset.smul_sum, smul_smul]

def mul_vec_linear_map (x : complex_coordinate_condition n ℚ_[l]) : transform_compatible n ℚ_[l] →ₗ[ℚ_[l]] complex_coordinate_condition n ℚ_[l] where
  toFun M := M *ᵥ x
  map_add' M N := add_mulVec M N x
  map_smul' c M := smul_mulVec c M x

theorem padic_norm_mul_vec_le_1 (M : transform_compatible n ℚ_[l]) (v : complex_coordinate_condition n ℚ_[l]) : ‖M *ᵥ v‖ ≤ ‖M‖ * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [mulVec, dotProduct]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => ?_
  rw [norm_mul]
  exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm M) (norm_le_pi_norm v j) (norm_nonneg _) (norm_nonneg _)

theorem norm_ad_le (L : IntegralLieBracket n) (v : complex_coordinate_condition n ℚ_[l]) : ‖ad L ℚ_[l] v‖ ≤ ‖v‖ := by
  rw [ad]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => ?_
  have hC : ‖(L.c i).map (Int.cast : ℤ → ℚ_[l])‖ ≤ 1 :=
    (padic_inv_norm_le_of_dvd zero_le_one).2 fun a b => by simpa using Padic.norm_int_le_one (p := l) (L.c i a b)
  rw [norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hC).trans (norm_le_pi_norm v i)

theorem binomial_antidiagonal_expansion (L : IntegralLieBracket n) {D : transform_compatible n ℚ_[l]}
    (hD : ∀ x, D * ad L ℚ_[l] x - ad L ℚ_[l] x * D = ad L ℚ_[l] (D *ᵥ x)) (x : complex_coordinate_condition n ℚ_[l]) (k : ℕ) :
    D ^ k * ad L ℚ_[l] x =
      ∑ exists_coordinate_slice_degree_lt_three ∈ Finset.HasAntidiagonal.antidiagonal k, k.choose exists_coordinate_slice_degree_lt_three.1 • (ad L ℚ_[l] (D ^ exists_coordinate_slice_degree_lt_three.1 *ᵥ x) * D ^ exists_coordinate_slice_degree_lt_three.2) := by
  set SeparatingLevelCoordinates := LinearMap.mulLeft ℚ_[l] D
  set ThetaAdditionLaw := LinearMap.mulRight ℚ_[l] D
  set δ := SeparatingLevelCoordinates - ThetaAdditionLaw
  have hc : Commute δ ThetaAdditionLaw := (LinearMap.commute_mulLeft_right D D).sub_left (Commute.refl ThetaAdditionLaw)
  have h1 : ∀ M, δ M = D * M - M * D := fun M => rfl
  have hδ : ∀ p y, (δ ^ p) (ad L ℚ_[l] y) = ad L ℚ_[l] (D ^ p *ᵥ y) := by
    intro p
    induction p with
    | zero => intro y; simp
    | succ p ih =>
      intro y
      rw [pow_succ', Module.End.mul_apply, ih, h1, hD, mulVec_mulVec, ← pow_succ']
  have e1 : SeparatingLevelCoordinates = δ + ThetaAdditionLaw := by simp [δ]
  have e2 : D ^ k * ad L ℚ_[l] x = (SeparatingLevelCoordinates ^ k) (ad L ℚ_[l] x) := by rw [LinearMap.pow_mulLeft]; rfl
  rw [e2, e1, hc.add_pow', LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun exists_coordinate_slice_degree_lt_three _ => ?_
  rw [LinearMap.smul_apply, (hc.pow_pow exists_coordinate_slice_degree_lt_three.1 exists_coordinate_slice_degree_lt_three.2).eq, Module.End.mul_apply, hδ, LinearMap.pow_mulRight]
  rfl

theorem padic_transform_intertwines_ad (L : IntegralLieBracket n) {D : transform_compatible n ℚ_[l]} (h : ‖D‖ ≤ prime_radius l ^ 2)
    (hD : ∀ x, D * ad L ℚ_[l] x - ad L ℚ_[l] x * D = ad L ℚ_[l] (D *ᵥ x)) (x : complex_coordinate_condition n ℚ_[l]) :
    padic_matrix_transform D * ad L ℚ_[l] x = ad L ℚ_[l] (padic_matrix_transform D *ᵥ x) * padic_matrix_transform D := by
  let ψ : transform_compatible n ℚ_[l] →ₗ[ℚ_[l]] transform_compatible n ℚ_[l] := (padic_adjoint_linear_map L).comp (mul_vec_linear_map x)
  let h_loc_12414 := LinearMap.toContinuousLinearMap ψ
  have hs := summable_padic_matrix_series h
  have hf : Summable fun p => ‖ψ (padic_matrix_approximation D p)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun p => (norm_ad_le L _).trans (padic_norm_mul_vec_le_1 _ _)) ((summable_norm_padic_approximation h).mul_right ‖x‖)
  calc padic_matrix_transform D * ad L ℚ_[l] x = ∑' k, padic_matrix_approximation D k * ad L ℚ_[l] x := (hs.tsum_mul_right _).symm
    _ = ∑' k, ∑ exists_coordinate_slice_degree_lt_three ∈ Finset.HasAntidiagonal.antidiagonal k, ψ (padic_matrix_approximation D exists_coordinate_slice_degree_lt_three.1) * padic_matrix_approximation D exists_coordinate_slice_degree_lt_three.2 := tsum_congr fun k => by
      rw [padic_matrix_approximation, smul_mul_assoc, binomial_antidiagonal_expansion L hD x k, Finset.smul_sum]
      refine Finset.sum_congr rfl fun exists_coordinate_slice_degree_lt_three hpq => ?_
      obtain ⟨p, q⟩ := exists_coordinate_slice_degree_lt_three
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpq
      simp only at hpq ⊢
      subst hpq
      rw [padic_matrix_approximation, padic_matrix_approximation, map_smul, smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℚ_[l], smul_smul, inv_factorial_mul_choose_1]
      rfl
    _ = (∑' p, ψ (padic_matrix_approximation D p)) * ∑' q, padic_matrix_approximation D q :=
      (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf (summable_norm_padic_approximation h)).symm
    _ = ψ (padic_matrix_transform D) * padic_matrix_transform D := by
      rw [padic_matrix_transform]
      congr 1
      exact (h_loc_12414.map_tsum hs).symm
    _ = _ := rfl

theorem padic_transform_is_automorphism (L : IntegralLieBracket n) {D : transform_compatible n ℚ_[l]} (h : ‖D‖ ≤ prime_radius l ^ 2)
    (hD : ∀ x, D * ad L ℚ_[l] x - ad L ℚ_[l] x * D = ad L ℚ_[l] (D *ᵥ x)) : finite_scale_index.Lie.ProductFieldAutomorphism L (padic_matrix_transform D) := by
  have h' : ‖-D‖ ≤ prime_radius l ^ 2 := by rwa [norm_neg]
  have ite_101 := padic_transform_mul_neg h'
  rw [neg_neg] at ite_101
  exact ⟨⟨⟨padic_matrix_transform D, padic_matrix_transform (-D), padic_transform_mul_neg h, ite_101⟩, rfl⟩, padic_transform_intertwines_ad L h hD⟩

theorem commutator_smul_ad_eq_ad (L : IntegralLieBracket n) (c : ℚ_[l]) (y x : complex_coordinate_condition n ℚ_[l]) :
    (c • ad L ℚ_[l] y) * ad L ℚ_[l] x - ad L ℚ_[l] x * (c • ad L ℚ_[l] y) =
      ad L ℚ_[l] ((c • ad L ℚ_[l] y) *ᵥ x) := by
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_mulVec, finite_scale_index.L.ad_smul_of_comm_ring, finite_scale_index.L.ad_mul_vec_eq_commutator]

theorem padic_transform_inv (L : IntegralLieBracket n) {X : transform_compatible n ℚ_[l]} (h : ‖X‖ ≤ prime_radius l ^ 2)
    (hD : ∀ x, X * ad L ℚ_[l] x - ad L ℚ_[l] x * X = ad L ℚ_[l] (X *ᵥ x)) :
    local_bracket_compatibility L (padic_matrix_transform X) ∧ (padic_matrix_transform X)⁻¹ = padic_matrix_transform (-X) := by
  have h' : ‖-X‖ ≤ prime_radius l ^ 2 := by rwa [norm_neg]
  have e : (padic_matrix_transform X)⁻¹ = padic_matrix_transform (-X) := Matrix.inv_eq_right_inv (padic_transform_mul_neg h)
  refine ⟨⟨padic_transform_is_automorphism L h hD, (padic_inv_norm_le_of_dvd zero_le_one).1 (padic_transform_norm_le_one h), ?_⟩, e⟩
  rw [e]; exact (padic_inv_norm_le_of_dvd zero_le_one).1 (padic_transform_norm_le_one h')

theorem padic_transform_preserves_subspace {A : transform_compatible n ℚ_[l]} (h : ‖A‖ ≤ prime_radius l ^ 2) (V : Submodule ℚ_[l] (complex_coordinate_condition n ℚ_[l]))
    (hV : ∀ v ∈ V, A *ᵥ v ∈ V) : ∀ v ∈ V, padic_matrix_transform A *ᵥ v ∈ V := by
  intro v wed_100
  have hk : ∀ k, padic_matrix_approximation A k *ᵥ v ∈ V := fun k => by
    rw [padic_matrix_approximation, smul_mulVec]
    refine V.smul_mem _ ?_
    induction k with
    | zero => simpa using wed_100
    | succ k ih => rw [pow_succ', ← mulVec_mulVec]; exact hV _ ih
  have hs : HasSum (fun k => padic_matrix_approximation A k *ᵥ v) (padic_matrix_transform A *ᵥ v) :=
    (summable_padic_matrix_series h).hasSum.mapL (LinearMap.toContinuousLinearMap (mul_vec_linear_map v))
  exact V.closed_of_finiteDimensional.mem_of_tendsto hs.tendsto_sum_nat
    (Eventually.of_forall fun N => V.sum_mem fun k _ => hk k)

theorem padic_transform_commute {A T : transform_compatible n ℚ_[l]} (h : ‖A‖ ≤ prime_radius l ^ 2) (c : Commute A T) : Commute (padic_matrix_transform A) T := by
  have hs := summable_padic_matrix_series h
  show padic_matrix_transform A * T = T * padic_matrix_transform A
  exact (hs.tsum_mul_right T).symm.trans ((tsum_congr fun k => by
    show padic_matrix_approximation A k * T = T * padic_matrix_approximation A k
    rw [padic_matrix_approximation, smul_mul_assoc, mul_smul_comm, (c.pow_left k).eq]).trans (hs.tsum_mul_left T))

theorem prime_zpow_neg_eq_radius_pow (m : ℕ) : (l : ℝ) ^ (-(m : ℤ)) = prime_radius l ^ m := by
  rw [prime_radius, Padic.norm_p, _root_.zpow_neg, zpow_natCast, inv_pow]

theorem lie_coordinate_transform_one (𝔥 : polynomial_base n ℚ_[l]) (m : ℕ) : lie_coordinate_transform 𝔥 m (1 : transform_compatible n ℚ_[l]) :=
  fun a ha _ => ⟨a, ha, by rw [one_mulVec, sub_self, norm_zero]; positivity⟩

theorem lie_coordinates_of_norm_le (𝔥 : polynomial_base n ℚ_[l]) {m : ℕ} {g : transform_compatible n ℚ_[l]} (h : ‖g - 1‖ ≤ prime_radius l ^ m) : lie_coordinate_transform 𝔥 m g :=
  fun a ha nonarchimedean_sum_le_one_mul => ⟨a, ha, by
    rw [prime_zpow_neg_eq_radius_pow]
    have e : g *ᵥ a - a = (g - 1) *ᵥ a := by rw [sub_mulVec, one_mulVec]
    rw [e]
    exact ((padic_norm_mul_vec_le_1 _ _).trans (mul_le_of_le_one_right (norm_nonneg _) nonarchimedean_sum_le_one_mul)).trans h⟩

theorem lie_transform_of_invariant_subspace (𝔥 : polynomial_base n ℚ_[l]) (m : ℕ) {g : transform_compatible n ℚ_[l]} (h : ∀ a ∈ 𝔥, g *ᵥ a ∈ 𝔥) : lie_coordinate_transform 𝔥 m g :=
  fun a ha _ => ⟨g *ᵥ a, h a ha, by rw [sub_self, norm_zero]; positivity⟩

theorem lie_coordinates_mul {𝔥 : polynomial_base n ℚ_[l]} {m : ℕ} {u v : transform_compatible n ℚ_[l]} (hu : ‖u‖ ≤ 1) (wed_100 : ‖v‖ ≤ 1)
    (pu : lie_coordinate_transform 𝔥 m u) (complex_coordinate_components : lie_coordinate_transform 𝔥 m v) : lie_coordinate_transform 𝔥 m (u * v) := fun a ha nonarchimedean_sum_le_one_mul => by
  obtain ⟨b, hb, pulled_back_operator_condition⟩ := complex_coordinate_components a ha nonarchimedean_sum_le_one_mul
  have nb : ‖b‖ ≤ 1 := by
    have e : b = v *ᵥ a + -(v *ᵥ a - b) := by abel
    rw [e]
    refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact (padic_norm_mul_vec_le_1 _ _).trans (mul_le_one₀ wed_100 (norm_nonneg _) nonarchimedean_sum_le_one_mul)
    · rw [norm_neg]
      rw [prime_zpow_neg_eq_radius_pow] at pulled_back_operator_condition
      exact pulled_back_operator_condition.trans (pow_le_one₀ prime_radius_pos.le prime_radius_lt_one.le)
  obtain ⟨b', hb', h_loc_7124⟩ := pu b hb nb
  refine ⟨b', hb', ?_⟩
  have e : (u * v) *ᵥ a - b' = u *ᵥ (v *ᵥ a - b) + (u *ᵥ b - b') := by
    rw [← mulVec_mulVec, mulVec_sub]; abel
  rw [e]
  refine (norm_add_le_max _ _).trans (max_le ?_ h_loc_7124)
  exact ((padic_norm_mul_vec_le_1 _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hu)).trans pulled_back_operator_condition

theorem norm_pow_sub_pow_le_2 (X X' : transform_compatible n ℚ_[l]) {r : ℝ} (hr : 0 ≤ r) (hX : ‖X‖ ≤ r) (hX' : ‖X'‖ ≤ r) (k : ℕ) :
    ‖X' ^ (k + 1) - X ^ (k + 1)‖ ≤ r ^ k * ‖X' - X‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : X' ^ (k + 1 + 1) - X ^ (k + 1 + 1) =
        X' * (X' ^ (k + 1) - X ^ (k + 1)) + (X' - X) * X ^ (k + 1) := by
      rw [pow_succ' X' (k + 1), pow_succ' X (k + 1), mul_sub, sub_mul]; abel
    rw [e]
    refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
    · refine (norm_mul_entry_le _ _).trans ?_
      calc ‖X'‖ * ‖X' ^ (k + 1) - X ^ (k + 1)‖ ≤ r * (r ^ k * ‖X' - X‖) :=
            mul_le_mul hX' ih (norm_nonneg _) hr
        _ = r ^ (k + 1) * ‖X' - X‖ := by ring
    · refine (norm_mul_entry_le _ _).trans ?_
      calc ‖X' - X‖ * ‖X ^ (k + 1)‖ ≤ ‖X' - X‖ * r ^ (k + 1) :=
            mul_le_mul_of_nonneg_left ((norm_matrix_pow_le X _).trans (pow_le_pow_left₀ (norm_nonneg _) hX _)) (norm_nonneg _)
        _ = r ^ (k + 1) * ‖X' - X‖ := by ring

theorem padic_transform_linear_error_bound {X X' : transform_compatible n ℚ_[l]} {r : ℝ} (hr : r ≤ prime_radius l ^ 2) (hX : ‖X‖ ≤ r) (hX' : ‖X'‖ ≤ r) :
    ‖padic_matrix_transform X' - padic_matrix_transform X - (X' - X)‖ ≤ (prime_radius l)⁻¹ ^ 2 * r * ‖X' - X‖ := by
  have tendsto_inv_pow_at_top_zero : 0 ≤ r := (norm_nonneg _).trans hX
  have s1 := summable_padic_matrix_series (hX.trans hr)
  have s2 := summable_padic_matrix_series (hX'.trans hr)
  have t1 := (summable_nat_add_iff 2).2 s1
  have t2 := (summable_nat_add_iff 2).2 s2
  have e : padic_matrix_transform X' - padic_matrix_transform X - (X' - X) = ∑' k, (padic_matrix_approximation X' (k + 2) - padic_matrix_approximation X (k + 2)) := by
    rw [Summable.tsum_sub t2 t1]
    have a1 := s1.sum_add_tsum_nat_add 2
    have a2 := s2.sum_add_tsum_nat_add 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, padic_matrix_approximation_zero, padic_approximation_one] at a1 a2
    rw [padic_matrix_transform, padic_matrix_transform, ← a1, ← a2]
    abel
  rw [e]
  have hq : (prime_radius l)⁻¹ * r ≤ 1 := by
    rw [inv_mul_le_iff₀ prime_radius_pos, mul_one]
    exact hr.trans (pow_le_of_le_one prime_radius_pos.le prime_radius_lt_one.le two_ne_zero)
  refine padic_norm_tsum_le (t2.sub t1) (by positivity) fun k => ?_
  have e2 : padic_matrix_approximation X' (k + 2) - padic_matrix_approximation X (k + 2) = (((k + 2).factorial : ℚ_[l]))⁻¹ • (X' ^ (k + 2) - X ^ (k + 2)) := by
    rw [padic_matrix_approximation, padic_matrix_approximation, smul_sub]
  rw [e2, norm_smul, norm_inv]
  have f := prime_radius_pow_le_norm_factorial (l := l) (k + 2)
  have p := norm_pow_sub_pow_le_2 X X' tendsto_inv_pow_at_top_zero hX hX' (k + 1)
  calc ‖(((k + 2).factorial : ℕ) : ℚ_[l])‖⁻¹ * ‖X' ^ (k + 2) - X ^ (k + 2)‖
      ≤ ((prime_radius l) ^ (k + 2))⁻¹ * (r ^ (k + 1) * ‖X' - X‖) :=
        mul_le_mul (inv_anti₀ (pow_pos prime_radius_pos _) f) p (norm_nonneg _) (by positivity)
    _ = ((prime_radius l)⁻¹ * r) ^ k * ((prime_radius l)⁻¹ ^ 2 * r * ‖X' - X‖) := by rw [← inv_pow]; ring
    _ ≤ 1 * ((prime_radius l)⁻¹ ^ 2 * r * ‖X' - X‖) := by gcongr; exact pow_le_one₀ (by positivity) hq
    _ = _ := one_mul _

theorem padic_remainder_bound {X X' : transform_compatible n ℚ_[l]} {r : ℝ} (hr : r ≤ prime_radius l ^ 2) (hX : ‖X‖ ≤ r) (hX' : ‖X'‖ ≤ r) :
    ‖padic_matrix_transform (-X) * padic_matrix_transform X' - 1 - (X' - X)‖ ≤ (prime_radius l)⁻¹ ^ 2 * r * ‖X' - X‖ := by
  have tendsto_inv_pow_at_top_zero : 0 ≤ r := (norm_nonneg _).trans hX
  have h1 : ‖-X‖ ≤ prime_radius l ^ 2 := by rw [norm_neg]; exact hX.trans hr
  have hinv : padic_matrix_transform (-X) * padic_matrix_transform X = 1 := by
    have := padic_transform_mul_neg h1
    rwa [neg_neg] at this
  have e : padic_matrix_transform (-X) * padic_matrix_transform X' - 1 - (X' - X) =
      padic_matrix_transform (-X) * (padic_matrix_transform X' - padic_matrix_transform X - (X' - X)) + (padic_matrix_transform (-X) - 1) * (X' - X) := by
    rw [mul_sub, mul_sub, hinv, sub_mul, one_mul]; abel
  rw [e]
  have bracket_quadratic_form_le : (prime_radius l)⁻¹ ^ 2 * r ≤ 1 := by
    rw [inv_pow, inv_mul_le_iff₀ (pow_pos prime_radius_pos 2), mul_one]; exact hr
  have n1 : ‖padic_matrix_transform (-X) - 1‖ ≤ r := by
    have h2 := matrix_transform_remainder_le h1
    have e2 : padic_matrix_transform (-X) - 1 = (padic_matrix_transform (-X) - 1 - -X) + -X := by abel
    rw [e2]
    refine (norm_add_le_max _ _).trans (max_le (h2.trans ?_) (by rw [norm_neg]; exact hX))
    rw [norm_neg]
    calc (prime_radius l)⁻¹ ^ 2 * ‖X‖ ^ 2 ≤ (prime_radius l)⁻¹ ^ 2 * r ^ 2 := by gcongr
      _ = ((prime_radius l)⁻¹ ^ 2 * r) * r := by ring
      _ ≤ 1 * r := by gcongr
      _ = r := one_mul r
  have one_le : 1 ≤ (prime_radius l)⁻¹ ^ 2 := one_le_pow₀ ((one_le_inv₀ prime_radius_pos).2 prime_radius_lt_one.le)
  refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
  · exact (norm_mul_entry_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (padic_transform_norm_le_one h1)).trans (padic_transform_linear_error_bound hr hX hX'))
  · refine (norm_mul_entry_le _ _).trans ?_
    calc ‖padic_matrix_transform (-X) - 1‖ * ‖X' - X‖ ≤ r * ‖X' - X‖ := mul_le_mul_of_nonneg_right n1 (norm_nonneg _)
      _ ≤ (prime_radius l)⁻¹ ^ 2 * r * ‖X' - X‖ :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_left tendsto_inv_pow_at_top_zero one_le) (norm_nonneg _)

theorem norm_padic_transform_sub_one_le {A : transform_compatible n ℚ_[l]} (h : ‖A‖ ≤ prime_radius l ^ 2) : ‖padic_matrix_transform A - 1‖ ≤ ‖A‖ := by
  have e : padic_matrix_transform A - 1 = (padic_matrix_transform A - 1 - A) + A := by abel
  rw [e]
  refine (norm_add_le_max _ _).trans (max_le ((matrix_transform_remainder_le h).trans ?_) le_rfl)
  have q : (prime_radius l)⁻¹ ^ 2 * ‖A‖ ≤ 1 := by
    rw [inv_pow, inv_mul_le_iff₀ (pow_pos prime_radius_pos 2), mul_one]; exact h
  calc (prime_radius l)⁻¹ ^ 2 * ‖A‖ ^ 2 = ((prime_radius l)⁻¹ ^ 2 * ‖A‖) * ‖A‖ := by ring
    _ ≤ 1 * ‖A‖ := by gcongr
    _ = ‖A‖ := one_mul _

end Exp

section h_arg_5309
variable {l : ℕ} [Fact l.Prime] {n : ℕ}
open finite_scale_index.E.comm_ring_condition

theorem exists_uniform_lie_scaling (L : IntegralLieBracket n) (𝔥 : polynomial_base n ℚ_[l]) (C : Submodule ℚ_[l] (complex_coordinate_condition n ℚ_[l])) (hC : C ⊓ exists_spanning_field_generators L 𝔥 = ⊥) :
    ∃ (S : Finset (complex_coordinate_condition n ℚ_[l])) (N : ℕ) (K : ℝ), 0 < K ∧ (∀ s ∈ S, s ∈ 𝔥) ∧
      (∀ s ∈ S, ‖(l : ℚ_[l]) ^ N • s‖ ≤ 1) ∧
      ∀ y ∈ C, ∀ (F : transform_compatible n ℚ_[l]) (δ : ℝ), 0 ≤ δ →
        (∀ s ∈ S, ∃ b ∈ 𝔥, ‖(ad L ℚ_[l] y + F) *ᵥ ((l : ℚ_[l]) ^ N • s) - b‖ ≤ δ) →
          ‖y‖ ≤ K * max δ ‖F‖ := by
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian 𝔥
  have HomogeneousMonomialCircuit : ∀ s ∈ S, s ∈ 𝔥 := fun s hs => hS ▸ Submodule.subset_span hs
  obtain ⟨N, hN⟩ : ∃ N : ℕ, prime_radius l ^ N * (∑ s ∈ S, ‖s‖) ≤ 1 := by
    have h0 : 0 ≤ ∑ s ∈ S, ‖s‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (by positivity : (0 : ℝ) < ∑ s ∈ S, ‖s‖ + 1)) (prime_radius_lt_one (l := l))
    refine ⟨N, ?_⟩
    calc prime_radius l ^ N * ∑ s ∈ S, ‖s‖ ≤ (∑ s ∈ S, ‖s‖ + 1)⁻¹ * (∑ s ∈ S, ‖s‖ + 1) := by
          gcongr
          linarith
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have coordinate_pair_subspace : ∀ s ∈ S, ‖(l : ℚ_[l]) ^ N • s‖ ≤ 1 := fun s hs => by
    rw [norm_smul, norm_pow]
    exact (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun x : complex_coordinate_condition n ℚ_[l] => ‖x‖) (fun x _ => norm_nonneg x) hs) (by positivity)).trans hN
  obtain ⟨H', hc⟩ := Submodule.exists_isCompl 𝔥
  let π : complex_coordinate_condition n ℚ_[l] →ₗ[ℚ_[l]] complex_coordinate_condition n ℚ_[l] := H'.projection 𝔥 hc.symm
  have h_loc_6113 : ∀ v, π v = 0 ↔ v ∈ 𝔥 := fun v => Submodule.projection_apply_eq_zero_iff hc.symm
  let h_loc_10410 := LinearMap.toContinuousLinearMap π
  let Φ : C →ₗ[ℚ_[l]] (↥S → complex_coordinate_condition n ℚ_[l]) :=
    LinearMap.pi fun s : ↥S => π ∘ₗ (mul_vec_linear_map ((l : ℚ_[l]) ^ N • (s : complex_coordinate_condition n ℚ_[l]))) ∘ₗ (padic_adjoint_linear_map L) ∘ₗ C.subtype
  have h_loc_20005 : ∀ (y : C) (s : ↥S), Φ y s = π (ad L ℚ_[l] y *ᵥ ((l : ℚ_[l]) ^ N • (s : complex_coordinate_condition n ℚ_[l]))) := fun _ _ => rfl
  have h_loc_9975 : LinearMap.ker Φ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro y hy
    have h1 : ∀ s ∈ S, ad L ℚ_[l] y *ᵥ ((l : ℚ_[l]) ^ N • s) ∈ 𝔥 := fun s hs =>
      (h_loc_6113 _).1 ((h_loc_20005 y ⟨s, hs⟩).symm.trans (congrFun hy ⟨s, hs⟩))
    have h2 : ∀ s ∈ S, ad L ℚ_[l] y *ᵥ s ∈ 𝔥 := fun s hs => by
      have := 𝔥.smul_mem (((l : ℚ_[l]) ^ N)⁻¹) (h1 s hs)
      rwa [mulVec_smul, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ analytic_at_of_local_condition), one_smul] at this
    have h3 : Submodule.span ℚ_[l] (S : Set (complex_coordinate_condition n ℚ_[l])) ≤ 𝔥.comap (ad L ℚ_[l] y).mulVecLin :=
      Submodule.span_le.2 fun s hs => h2 s hs
    rw [hS] at h3
    have h4 : (y : complex_coordinate_condition n ℚ_[l]) ∈ exists_spanning_field_generators L 𝔥 := by
      simp only [exists_spanning_field_generators, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply]
      intro b hb
      rw [finite_scale_index.L.ad_mul_vec_eq_neg_swap]
      exact 𝔥.neg_mem (h3 hb)
    have h5 : (y : complex_coordinate_condition n ℚ_[l]) ∈ C ⊓ exists_spanning_field_generators L 𝔥 := ⟨y.2, h4⟩
    rw [hC] at h5
    exact Subtype.ext ((Submodule.mem_bot _).1 h5)
  obtain ⟨K0, h_arg_5634, hK0⟩ := Φ.exists_antilipschitzWith h_loc_9975
  refine ⟨S, N, K0 * (2 * ‖h_loc_10410‖) + 1, by positivity, HomogeneousMonomialCircuit, coordinate_pair_subspace, fun y hy F δ δ0 hb => ?_⟩
  have hm : 0 ≤ max δ ‖F‖ := le_max_of_le_left δ0
  have hΦ : ‖Φ ⟨y, hy⟩‖ ≤ 2 * ‖h_loc_10410‖ * max δ ‖F‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun s => ?_
    obtain ⟨b, h_loc_13085, pulled_back_operator_condition⟩ := hb s s.2
    set w := (l : ℚ_[l]) ^ N • (s : complex_coordinate_condition n ℚ_[l])
    have e : Φ ⟨y, hy⟩ s = π ((ad L ℚ_[l] y + F) *ᵥ w - b) - π (F *ᵥ w) := by
      rw [map_sub, (h_loc_6113 b).2 h_loc_13085, sub_zero, add_mulVec, map_add, add_sub_cancel_right]
      rfl
    rw [e]
    have n1 : ‖π ((ad L ℚ_[l] y + F) *ᵥ w - b)‖ ≤ ‖h_loc_10410‖ * δ :=
      (h_loc_10410.le_opNorm _).trans (mul_le_mul_of_nonneg_left pulled_back_operator_condition (norm_nonneg _))
    have power_growth_estimate_of_le_pow : ‖π (F *ᵥ w)‖ ≤ ‖h_loc_10410‖ * ‖F‖ :=
      (h_loc_10410.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((padic_norm_mul_vec_le_1 _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (coordinate_pair_subspace s s.2))) (norm_nonneg _))
    calc _ ≤ ‖h_loc_10410‖ * δ + ‖h_loc_10410‖ * ‖F‖ := (norm_sub_le _ _).trans (add_le_add n1 power_growth_estimate_of_le_pow)
      _ ≤ ‖h_loc_10410‖ * max δ ‖F‖ + ‖h_loc_10410‖ * max δ ‖F‖ := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
      _ = 2 * ‖h_loc_10410‖ * max δ ‖F‖ := by ring
  have h1 := hK0.le_mul_dist ⟨y, hy⟩ 0
  rw [dist_zero_right, map_zero, dist_zero_right] at h1
  calc ‖y‖ = ‖(⟨y, hy⟩ : C)‖ := rfl
    _ ≤ K0 * ‖Φ ⟨y, hy⟩‖ := h1
    _ ≤ K0 * (2 * ‖h_loc_10410‖ * max δ ‖F‖) := by gcongr
    _ ≤ (K0 * (2 * ‖h_loc_10410‖) + 1) * max δ ‖F‖ := by nlinarith

end h_arg_5309

section h_arg_9629
variable {l : ℕ} [Fact l.Prime] {n : ℕ}
open finite_scale_index.E.comm_ring_condition

theorem padic_norm_nat_cast_le_one (a : ℕ) : ‖((a : ℕ) : ℚ_[l])‖ ≤ 1 := by
  have := Padic.norm_int_le_one (p := l) (a : ℤ)
  rwa [Int.cast_natCast] at this

theorem padic_distance_lower_bound_of_ne {m : ℕ} {a b : Fin (l ^ m)} (h : a ≠ b) :
    prime_radius l ^ m < ‖(((b : ℕ) : ℚ_[l]) - ((a : ℕ) : ℚ_[l]))‖ := by
  by_contra hc
  push_neg at hc
  have e : (((b : ℕ) : ℚ_[l]) - ((a : ℕ) : ℚ_[l])) = ((((b : ℕ) : ℤ) - ((a : ℕ) : ℤ) : ℤ) : ℚ_[l]) := by push_cast; ring
  rw [e, ← prime_zpow_neg_eq_radius_pow] at hc
  have hd := (Padic.norm_int_le_pow_iff_dvd _ _).1 hc
  have hlt : |(((b : ℕ) : ℤ) - ((a : ℕ) : ℤ))| < ((l : ℤ) ^ m) := by
    have ha : ((a : ℕ) : ℤ) < ((l ^ m : ℕ) : ℤ) := by exact_mod_cast a.isLt
    have hb : ((b : ℕ) : ℤ) < ((l ^ m : ℕ) : ℤ) := by exact_mod_cast b.isLt
    rw [← Nat.cast_pow, abs_lt]
    generalize ((l ^ m : ℕ) : ℤ) = Q at *
    constructor <;> omega
  have h0 := Int.eq_zero_of_abs_lt_dvd hd hlt
  exact h (Fin.ext (by omega))

theorem card_lower_bound_of_lie_dimension (L : IntegralLieBracket n) (𝔥 : polynomial_base n ℚ_[l]) (C : Submodule ℚ_[l] (complex_coordinate_condition n ℚ_[l])) (hC : C ⊓ exists_spanning_field_generators L 𝔥 = ⊥)
    {r : ℝ} (tendsto_inv_pow_at_top_zero : 0 < r) : ∃ c : ℕ, ∀ m, ∃ s : Finset (transform_compatible n ℚ_[l]),
      l ^ (m * Module.finrank ℚ_[l] C) ≤ c * s.card ∧
        ∀ g ∈ s, local_bracket_compatibility L g ∧ rational_matrix_point_condition r g 1 ∧ ∀ g' ∈ s, lie_coordinate_transform 𝔥 m (g⁻¹ * g') → g = g' := by
  classical
  obtain ⟨S, N, K, K0, HomogeneousMonomialCircuit, coordinate_pair_subspace, hsep⟩ := exists_uniform_lie_scaling L 𝔥 C hC
  set d := Module.finrank ℚ_[l] C
  let bounded_constant := Module.finBasis ℚ_[l] C
  let β : (Fin d → ℚ_[l]) →ₗ[ℚ_[l]] complex_coordinate_condition n ℚ_[l] := C.subtype ∘ₗ bounded_constant.equivFun.symm.toLinearMap
  have h_mem_358 : ∀ t, β t ∈ C := fun t => (bounded_constant.equivFun.symm t).2
  have βi : LinearMap.ker β = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    exact C.injective_subtype.comp bounded_constant.equivFun.symm.injective
  obtain ⟨padic_matrix_set_transform, h_arg_4784, h_le_5319⟩ := β.exists_antilipschitzWith βi
  set B := ∑ i, ‖(bounded_constant i : complex_coordinate_condition n ℚ_[l])‖
  have constantZero_1 : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h_loc_11862 : ∀ t : Fin d → ℚ_[l], ‖t‖ ≤ 1 → ‖β t‖ ≤ B := fun t ht => by
    have e : β t = ∑ i, t i • (bounded_constant i : complex_coordinate_condition n ℚ_[l]) := by
      show ((bounded_constant.equivFun.symm t : C) : complex_coordinate_condition n ℚ_[l]) = _
      rw [Module.Basis.equivFun_symm_apply, Submodule.coe_sum]
      simp only [Submodule.coe_smul]
      try rfl
    rw [e]
    refine norm_sum_le_of_forall_le_of_nonneg constantZero_1 fun i _ => ?_
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((norm_le_pi_norm t i).trans ht)).trans
      (Finset.single_le_sum (f := fun j => ‖(bounded_constant j : complex_coordinate_condition n ℚ_[l])‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i))
  have rho_eq_of_mem_level_two : 0 < prime_radius l ^ 2 := pow_pos prime_radius_pos 2
  set μ := min (prime_radius l ^ 2) (min r (prime_radius l ^ 2 / K))
  have mu_ne_zero : 0 < μ := lt_min rho_eq_of_mem_level_two (lt_min tendsto_inv_pow_at_top_zero (div_pos rho_eq_of_mem_level_two K0))
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos mu_ne_zero (by linarith : (0 : ℝ) < B + 1)) (prime_radius_lt_one (l := l))
  set R := prime_radius l ^ k * B
  have hR : R < μ := by
    have exists_integral_regular_representation : 0 ≤ prime_radius l ^ k := pow_nonneg prime_radius_pos.le k
    calc R ≤ prime_radius l ^ k * (B + 1) := mul_le_mul_of_nonneg_left (by linarith) exists_integral_regular_representation
      _ < μ / (B + 1) * (B + 1) := mul_lt_mul_of_pos_right hk (by linarith)
      _ = μ := div_mul_cancel₀ _ (by linarith)
  have maximal_valuation_difference : R ≤ prime_radius l ^ 2 := (hR.trans_le (min_le_left _ _)).le
  have has_prescribed_valuation_weights_1 : R < r := hR.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  set q := (prime_radius l)⁻¹ ^ 2 * R with h_loc_3709
  have has_prime_valuation_power_bound : K * q < 1 := by
    have h1 : R < prime_radius l ^ 2 / K := hR.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rw [lt_div_iff₀ K0] at h1
    calc K * q = (R * K) * (prime_radius l ^ 2)⁻¹ := by rw [h_loc_3709, inv_pow]; ring
      _ < prime_radius l ^ 2 * (prime_radius l ^ 2)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ rho_eq_of_mem_level_two.ne'
  have h_loc_12826 : (0 : ℝ) < padic_matrix_set_transform := NNReal.coe_pos.2 h_arg_4784
  obtain ⟨M0, first_period_eq⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (by positivity : (0 : ℝ) < K * padic_matrix_set_transform + 1)) (prime_radius_lt_one (l := l))
  have hM : prime_radius l ^ M0 * (K * padic_matrix_set_transform) ≤ 1 := by
    have p0 : 0 ≤ prime_radius l ^ M0 := pow_nonneg prime_radius_pos.le M0
    calc prime_radius l ^ M0 * (K * padic_matrix_set_transform) ≤ prime_radius l ^ M0 * (K * padic_matrix_set_transform + 1) := by gcongr; linarith
      _ ≤ (K * padic_matrix_set_transform + 1)⁻¹ * (K * padic_matrix_set_transform + 1) := by gcongr
      _ = 1 := inv_mul_cancel₀ (by positivity)
  refine ⟨l ^ ((k + M0) * d), fun m => ?_⟩
  set m' := m - (k + M0) with hm'
  let valuation_bound_weighted_family : (Fin d → Fin (l ^ m')) → Fin d → ℚ_[l] := fun t i => ((t i : ℕ) : ℚ_[l])
  have h_loc_22342 : ∀ t, ‖valuation_bound_weighted_family t‖ ≤ 1 := fun t => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => padic_norm_nat_cast_le_one _
  let X : (Fin d → Fin (l ^ m')) → transform_compatible n ℚ_[l] := fun t => ((l : ℚ_[l]) ^ k) • ad L ℚ_[l] (β (valuation_bound_weighted_family t))
  have hX : ∀ t, ‖X t‖ ≤ R := fun t => by
    show ‖((l : ℚ_[l]) ^ k) • ad L ℚ_[l] (β (valuation_bound_weighted_family t))‖ ≤ R
    rw [norm_smul, norm_pow]
    exact mul_le_mul_of_nonneg_left ((norm_ad_le L _).trans (h_loc_11862 _ (h_loc_22342 t))) (pow_nonneg (norm_nonneg _) k)
  let g : (Fin d → Fin (l ^ m')) → transform_compatible n ℚ_[l] := fun t => padic_matrix_transform (X t)
  have bounded_analytic_chart_of_prime : ∀ t, local_bracket_compatibility L (g t) ∧ (g t)⁻¹ = padic_matrix_transform (-X t) := fun t => padic_transform_inv L ((hX t).trans maximal_valuation_difference) (fun x => commutator_smul_ad_eq_ad L _ _ x)
  have core : ∀ t t', t ≠ t' → ¬ lie_coordinate_transform 𝔥 m ((g t)⁻¹ * g t') := by
    intro t t' h_loc_16547 hP
    set y := (l : ℚ_[l]) ^ k • (β (valuation_bound_weighted_family t') - β (valuation_bound_weighted_family t)) with h_loc_14963
    have y_eq_b_and_c : y ∈ C := C.smul_mem _ (C.sub_mem (h_mem_358 _) (h_mem_358 _))
    have specialize_coefficients : ad L ℚ_[l] y = X t' - X t := by
      rw [h_loc_14963, finite_scale_index.L.ad_smul_of_comm_ring, finite_scale_index.L.ad_sub_1, smul_sub]
    set F := (g t)⁻¹ * g t' - 1 - ad L ℚ_[l] y with h_diff_80
    have hF : ‖F‖ ≤ q * ‖y‖ := by
      have hb := padic_remainder_bound maximal_valuation_difference (hX t) (hX t')
      rw [← specialize_coefficients] at hb
      calc ‖F‖ = ‖padic_matrix_transform (-X t) * padic_matrix_transform (X t') - 1 - ad L ℚ_[l] y‖ := by rw [h_diff_80, (bounded_analytic_chart_of_prime t).2]
        _ ≤ q * ‖ad L ℚ_[l] y‖ := hb
        _ ≤ q * ‖y‖ := by gcongr; exact norm_ad_le L y
    have hy := hsep y y_eq_b_and_c F (prime_radius l ^ m) (by positivity) fun s hs => by
      obtain ⟨b, hb, pulled_back_operator_condition⟩ := hP ((l : ℚ_[l]) ^ N • s) (𝔥.smul_mem _ (HomogeneousMonomialCircuit s hs)) (coordinate_pair_subspace s hs)
      refine ⟨b - (l : ℚ_[l]) ^ N • s, 𝔥.sub_mem hb (𝔥.smul_mem _ (HomogeneousMonomialCircuit s hs)), ?_⟩
      rw [prime_zpow_neg_eq_radius_pow] at pulled_back_operator_condition
      have e : (ad L ℚ_[l] y + F) *ᵥ ((l : ℚ_[l]) ^ N • s) - (b - (l : ℚ_[l]) ^ N • s) =
          ((g t)⁻¹ * g t') *ᵥ ((l : ℚ_[l]) ^ N • s) - b := by
        rw [h_diff_80, add_sub_cancel, sub_mulVec, one_mulVec]
        abel
      rwa [e]
    have up : ‖y‖ ≤ K * prime_radius l ^ m := by
      rcases le_total (prime_radius l ^ m) ‖F‖ with h | h
      · rw [max_eq_right h] at hy
        have h2 : ‖y‖ ≤ K * (q * ‖y‖) := hy.trans (mul_le_mul_of_nonneg_left hF K0.le)
        have h3 : ‖y‖ ≤ 0 := by nlinarith [norm_nonneg y]
        exact h3.trans (by positivity)
      · rwa [max_eq_left h] at hy
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h_loc_16547
    have m1 : 0 < m' := by
      rcases Nat.eq_zero_or_pos m' with h0 | h0
      · exfalso
        have e1 : l ^ m' = 1 := by rw [h0, pow_zero]
        have a1 : (t i).val < 1 := lt_of_lt_of_eq (t i).isLt e1
        have a2 : (t' i).val < 1 := lt_of_lt_of_eq (t' i).isLt e1
        exact hi (Fin.ext (by omega))
      · exact h0
    have mm : m = m' + k + M0 := by omega
    have nonproportional_of_distinct_unit_residues := padic_distance_lower_bound_of_ne hi
    have d1 : prime_radius l ^ m' < ‖valuation_bound_weighted_family t' - valuation_bound_weighted_family t‖ := nonproportional_of_distinct_unit_residues.trans_le (norm_le_pi_norm (valuation_bound_weighted_family t' - valuation_bound_weighted_family t) i)
    have d2 : ‖valuation_bound_weighted_family t' - valuation_bound_weighted_family t‖ ≤ padic_matrix_set_transform * ‖β (valuation_bound_weighted_family t') - β (valuation_bound_weighted_family t)‖ := by
      have := h_le_5319.le_mul_dist (valuation_bound_weighted_family t') (valuation_bound_weighted_family t)
      rwa [dist_eq_norm, dist_eq_norm] at this
    have ny : ‖y‖ = prime_radius l ^ k * ‖β (valuation_bound_weighted_family t') - β (valuation_bound_weighted_family t)‖ := by
      rw [h_loc_14963, norm_smul, norm_pow]
    have low : K * prime_radius l ^ m < ‖y‖ := by
      rw [ny, mm, pow_add, pow_add]
      have exists_integral_regular_representation : 0 < prime_radius l ^ k := pow_pos prime_radius_pos k
      have h5 : prime_radius l ^ m' < padic_matrix_set_transform * ‖β (valuation_bound_weighted_family t') - β (valuation_bound_weighted_family t)‖ := d1.trans_le d2
      calc K * (prime_radius l ^ m' * prime_radius l ^ k * prime_radius l ^ M0)
          = prime_radius l ^ k * prime_radius l ^ m' * (prime_radius l ^ M0 * K) := by ring
        _ ≤ prime_radius l ^ k * prime_radius l ^ m' * (1 / padic_matrix_set_transform) := by
          gcongr
          rw [le_div_iff₀ h_loc_12826]
          linarith [hM]
        _ < prime_radius l ^ k * (padic_matrix_set_transform * ‖β (valuation_bound_weighted_family t') - β (valuation_bound_weighted_family t)‖) * (1 / padic_matrix_set_transform) := by gcongr
        _ = prime_radius l ^ k * ‖β (valuation_bound_weighted_family t') - β (valuation_bound_weighted_family t)‖ := by field_simp
    linarith
  have ginj : Function.Injective g := fun t t' e => by
    by_contra h
    apply core t t' h
    rw [← e, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (bounded_analytic_chart_of_prime t).1.1.1)]
    exact lie_coordinate_transform_one 𝔥 m
  refine ⟨Finset.univ.image g, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ ginj, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, ← pow_mul]
    have hm : m ≤ (k + M0) + m' := by omega
    calc l ^ (m * d) ≤ l ^ (((k + M0) + m') * d) :=
          Nat.pow_le_pow_right (Fact.out : l.Prime).pos (Nat.mul_le_mul_right d hm)
      _ = l ^ ((k + M0) * d) * l ^ (m' * d) := by rw [add_mul, pow_add]
  · intro symmetric_shear_conjugation hg0
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hg0
    refine ⟨(bounded_analytic_chart_of_prime t).1, (matrix_norm_lt_iff tendsto_inv_pow_at_top_zero).1 ((norm_padic_transform_sub_one_le ((hX t).trans maximal_valuation_difference)).trans_lt ((hX t).trans_lt has_prescribed_valuation_weights_1)), ?_⟩
    intro g1 hg1 hP
    obtain ⟨t', -, rfl⟩ := Finset.mem_image.1 hg1
    by_contra h
    exact core t t' (fun e => h (congrArg g e)) hP

end h_arg_9629

def valuation_ideal_condition_2 : Prop := ∀ n (L : IntegralLieBracket n) (l : ℕ) [Fact l.Prime] (𝔥 : polynomial_base n ℚ_[l]) (T : transform_compatible n ℚ_[l]), (homogeneous_system_of_integral_extension L).Nonempty →
  finite_scale_index.Lie.ProductFieldAutomorphism L T → IsOfFinOrder T → 𝔥.map T.mulVecLin = 𝔥 → (∃ a, T *ᵥ a - a ∉ exists_spanning_field_generators L 𝔥) → ∃ c : ℕ, ∀ m,
    ∃ s : Finset (transform_compatible n ℚ_[l]), s.card ≤ c * l ^ (m * (Module.finrank ℚ_[l] (complex_coordinate_condition n ℚ_[l] ⧸ exists_spanning_field_generators L 𝔥) - 1)) ∧
      ∀ g, local_bracket_compatibility L g → g * T = T * g → ∃ g' ∈ s, local_bracket_compatibility L g' ∧ lie_coordinate_transform 𝔥 m (g'⁻¹ * g)

theorem valuation_extension_of_local (h2 : valuation_ideal_condition_2) : intermediate_field_valuation_extension_property := by
  intro n L l _ 𝔥 T hp hT hfo hh ha r hr
  obtain ⟨c2, nor_101⟩ := h2 n L l 𝔥 T hp hT hfo hh ha
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (exists_spanning_field_generators L 𝔥)
  have bounded_relation_complexity_of_projection : Module.finrank ℚ_[l] C = Module.finrank ℚ_[l] (complex_coordinate_condition n ℚ_[l] ⧸ exists_spanning_field_generators L 𝔥) :=
    (Submodule.quotientEquivOfIsCompl _ _ hC).finrank_eq.symm
  have Cb : C ≠ ⊥ := fun h0 => by
    obtain ⟨a, ha⟩ := ha
    have e : exists_spanning_field_generators L 𝔥 = ⊤ := by simpa [h0] using hC.sup_eq_top
    exact ha (e ▸ Submodule.mem_top)
  have pos : 0 < Module.finrank ℚ_[l] C := Nat.pos_of_ne_zero fun h => Cb (Submodule.finrank_eq_zero.1 h)
  obtain ⟨c1, hc1⟩ := card_lower_bound_of_lie_dimension L 𝔥 C (by rw [inf_comm]; exact hC.inf_eq_bot) hr
  refine ⟨Module.finrank ℚ_[l] C - 1, max c1 c2, fun m => ⟨?_, ?_⟩⟩
  · obtain ⟨s, hs, hs'⟩ := hc1 m
    refine ⟨s, ?_, hs'⟩
    rw [Nat.sub_add_cancel pos]
    exact hs.trans (Nat.mul_le_mul_right _ (le_max_left _ _))
  · obtain ⟨s, hs, hs'⟩ := nor_101 m
    refine ⟨s, ?_, hs'⟩
    rw [bounded_relation_complexity_of_projection]
    exact hs.trans (Nat.mul_le_mul_right _ (le_max_right _ _))

section h_arg_13114
variable {l : ℕ} [Fact l.Prime] {n : ℕ}

theorem preserves_generator_span (L : IntegralLieBracket n) {T : transform_compatible n ℚ_[l]} (hT : finite_scale_index.Lie.ProductFieldAutomorphism L T) {𝔥 : polynomial_base n ℚ_[l]}
    (hh : 𝔥.map T.mulVecLin = 𝔥) : ∀ x ∈ exists_spanning_field_generators L 𝔥, T *ᵥ x ∈ exists_spanning_field_generators L 𝔥 := by
  intro x hx
  simp only [exists_spanning_field_generators, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply] at hx ⊢
  intro b hb
  rw [← hh] at hb
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hb
  rw [Matrix.mulVecLin_apply]
  have e : ad L ℚ_[l] (T *ᵥ y) *ᵥ (T *ᵥ x) = T *ᵥ (ad L ℚ_[l] y *ᵥ x) := by
    rw [mulVec_mulVec, ← hT.2 y, ← mulVec_mulVec]
  rw [e]
  have h1 := Submodule.mem_map_of_mem (f := T.mulVecLin) (hx y hy)
  rw [hh, Matrix.mulVecLin_apply] at h1
  exact h1

theorem fixed_space_finrank_of_nontrivial_action (L : IntegralLieBracket n) {T : transform_compatible n ℚ_[l]} (hT : finite_scale_index.Lie.ProductFieldAutomorphism L T) {𝔥 : polynomial_base n ℚ_[l]}
    (hh : 𝔥.map T.mulVecLin = 𝔥) (ha : ∃ a, T *ᵥ a - a ∉ exists_spanning_field_generators L 𝔥) :
    Module.finrank ℚ_[l] (LinearMap.ker (T.mulVecLin - LinearMap.id)) -
        Module.finrank ℚ_[l] ↥(LinearMap.ker (T.mulVecLin - LinearMap.id) ⊓ exists_spanning_field_generators L 𝔥) ≤
      Module.finrank ℚ_[l] (complex_coordinate_condition n ℚ_[l] ⧸ exists_spanning_field_generators L 𝔥) - 1 := by
  set F := LinearMap.ker (T.mulVecLin - LinearMap.id)
  set 𝔫 := exists_spanning_field_generators L 𝔥
  have hlt : F ⊔ 𝔫 < ⊤ := by
    refine lt_top_iff_ne_top.2 fun htop => ?_
    obtain ⟨a, ha⟩ := ha
    have hm : a ∈ F ⊔ 𝔫 := htop ▸ Submodule.mem_top
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 hm
    apply ha
    have hu' : T *ᵥ u = u := by
      have := LinearMap.mem_ker.1 hu
      rw [LinearMap.sub_apply, Matrix.mulVecLin_apply, LinearMap.id_apply, sub_eq_zero] at this
      exact this
    rw [mulVec_add, hu', add_sub_add_left_eq_sub]
    exact 𝔫.sub_mem (preserves_generator_span L hT hh w hw) hw
  have h1 : Module.finrank ℚ_[l] ↥(F ⊔ 𝔫) + Module.finrank ℚ_[l] ↥(F ⊓ 𝔫) =
      Module.finrank ℚ_[l] F + Module.finrank ℚ_[l] 𝔫 := Submodule.finrank_sup_add_finrank_inf_eq F 𝔫
  have h2 : Module.finrank ℚ_[l] ↥(F ⊔ 𝔫) < Module.finrank ℚ_[l] (complex_coordinate_condition n ℚ_[l]) := by
    have := Submodule.finrank_lt_finrank_of_lt hlt
    rwa [finrank_top] at this
  have h3 : Module.finrank ℚ_[l] (complex_coordinate_condition n ℚ_[l] ⧸ 𝔫) + Module.finrank ℚ_[l] 𝔫 = Module.finrank ℚ_[l] (complex_coordinate_condition n ℚ_[l]) :=
    Submodule.finrank_quotient_add_finrank 𝔫
  show Module.finrank ℚ_[l] F - Module.finrank ℚ_[l] ↥(F ⊓ 𝔫) ≤ Module.finrank ℚ_[l] (complex_coordinate_condition n ℚ_[l] ⧸ 𝔫) - 1
  omega

end h_arg_13114

end finite_scale_index.indexed_polynomial_row

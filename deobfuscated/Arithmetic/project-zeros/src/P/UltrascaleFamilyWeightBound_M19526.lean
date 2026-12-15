module

public import P.ExistsPrimeMeasureThreshold_M92190
public import P.PrimeTransformOffOne_M74070
public import P.RealPlacePairingLowerBound_M43364
public import P.CastNeOfZmodNe_M75659
public import P.FrameMatrixMono_M57486
public import P.SumLogPrimeDivisorsLe_M32515
public import P.AnalyticParameterEstimate_M98903
public import P.SevenLeScale_M02033

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.PrimeResidueFamily

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125.PrimeResidues_8 ExtendedRiemannHypothesis_1.BlockNormalForm.matrix_measure_condition ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm ExtendedRiemannHypothesis_1.BlockNormalForm.FiniteMeasure_2

open Classical in
def projective_residue_set (P : Nat.Primes) {k : ℕ} (ν : Fin k → ℤ) : Finset (OnePoint (ZMod (P : ℕ))) :=
  Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))

open com_125.Cone in
open Classical in
theorem ultrascale_family_weight_bound (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ]
    [DecidableEq σ] (e : endpoint_order_condition Pl h_arg_11590 σ) (st : σ → ℕ → ℝ → ℝ≥0)
    (hst : ∀ α, nonnegative_function_family_bound sc.n (st α)) (hle : ∀ α j μ, st α j μ ≤ 1) (mat_106 : scale_family_condition e st)
    (lo hi : ℝ) (hsupp : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi)
    (hs1 : ∀ α j μ, st α j μ ≠ 0 → 1 < μ) (hhi : hi ≤ 19 / 10 * lo) (hlh : lo ≤ hi)
    (σ' : ℝ≥0) (hσ1 : 1 ≤ σ') (h_loc_18522 : (σ' : ℝ) ≤ lo)
    (P : Nat.Primes) (h_le_1176 : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime]
    (E : σ → characteristic_locus → ZMod ((P : ℕ) ^ sc.n)) (hE : siegel_uniformization_1 fun o α => E α o)
    {k : ℕ} (hk : 3 ≤ k) (ν : Fin k → ℤ) (hinj : Function.Injective fun v => (ν v : ZMod P))
    (s : ℤ) (h_le_951 : ∀ v, (ν v : ZMod P) ≠ (s : ZMod P))
    (x : Fin k → w.A.M.F) (hermitian_pairing_eq_twice_norm_sq y : w.A.M.F) {δ₁ η AnalyticActionHypotheses : ℝ} (hδ₁ : 0 ≤ δ₁)
    (hx : ∀ v : Fin k, ∃ map_partial_sum : (w.core P).W'.M.F, admissible_parameter map_partial_sum ∧
      dist (w.A.map_105 P (x v)) ((w.core P).exi_102 (prime_power_fiber_scaling_finset_sum Finset.univ (Sum.elim
        (fun π => projective_residue_weight (w.sys P h_le_1176) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
          ((((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
        (fun i => sum_filtration_increments (w.sys P h_le_1176) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ map_partial_sum)) ≤ δ₁)
    (hxi : ∃ embed_doubled_index : (w.core P).W'.M.F, admissible_parameter embed_doubled_index ∧
      dist (w.A.map_105 P hermitian_pairing_eq_twice_norm_sq) ((w.core P).exi_102 (prime_power_fiber_scaling_finset_sum Finset.univ (Sum.elim
        (fun π => sum_filtration_increments (w.sys P h_le_1176) sc.n (pri_103 sc.n fun _ => 1) (E (e.lo π)))
        (fun i => sum_filtration_increments (w.sys P h_le_1176) sc.n (pri_103 sc.n fun _ => 1) (E (e (Sum.inr i))))) ⊞₂ embed_doubled_index)) ≤ δ₁)
    (hy : dist (w.A.map_105 P y) ((w.core P).exi_102 (prime_power_fiber_scaling_finset_sum Finset.univ (Sum.elim
        (fun π => projective_residue_weight (w.sys P h_le_1176) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
          (((s : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
        (fun i => sum_filtration_increments (w.sys P h_le_1176) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))))) ≤ δ₁)
    (D : weighted_atlas_transform.Data_1 w.A.M (k + 1)) (h_le_452 : ∀ u, isi_100 (D.z u) ≤ AnalyticActionHypotheses)
    (hDz : ∀ u : Fin k, dist (D.z u.castSucc) (σ' • x u) ≤ η)
    (h_loc_20039 : dist (D.z (Fin.last k)) (hi.toNNReal • hermitian_pairing_eq_twice_norm_sq) ≤ η)
    (hp : 16 * (sc.n : ℝ) ^ 2 * (k + 2) * hi ≤ (P : ℕ))
    (h_loc_22801 : 8 * √(sc.n : ℝ) * ((k + 1) * (AnalyticActionHypotheses + η + ((σ' : ℝ) + hi) * δ₁)) ≤ (P : ℕ))
    (z : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F) (hz : ∀ v, z (projective_residue_tuple P ν v) = w.A.map_105 P (D.z v.castSucc))
    (hzi : z OnePoint.infty = w.A.map_105 P (D.z (Fin.last k))) :
    k * σ' * stage_measure_bound sc.n st + hi * aggregate_statistic e sc.n st - 2 * Fintype.card Pl -
        ((k + 1) * (η + ((σ' : ℝ) + hi) * δ₁) * isi_100 y + δ₁ * ((k + 1) * (AnalyticActionHypotheses + η + ((σ' : ℝ) + hi) * δ₁))) ≤
      matrix_family_bilinear_form (finite_point_modification (P : ℕ) (insert OnePoint.infty (Finset.univ.image (projective_residue_tuple P ν))) z
        ((s : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))) (w.A.map_105 P y) := by
  have h_loc_6586 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have hlt_200 : (0 : ℝ) ≤ hi := by linarith
  have h_loc_19977 : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ hlt_200
  have hι : Function.Injective fun u : Fin k => (((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) :=
    fun a b h => hinj (OnePoint.coe_injective h)
  have hNcard : (projective_residue_set P ν).card = k := by
    rw [projective_residue_set, Finset.card_image_of_injective _ hι, Finset.card_univ, Fintype.card_fin]
  have h_loc_20540 : OnePoint.infty ∉ projective_residue_set P ν := by
    intro h
    rw [projective_residue_set, Finset.mem_image] at h
    obtain ⟨v, -, wed_100⟩ := h
    exact OnePoint.coe_ne_infty _ wed_100
  choose map_partial_sum h_mem_399 using hx
  obtain ⟨embed_doubled_index, five_dimensional_bracket⟩ := hxi
  obtain ⟨B, hB⟩ : ∃ B : Fin k → (w.core P).W'.M.F, ∀ u, B u = prime_power_fiber_scaling_finset_sum Finset.univ (Sum.elim
      (fun π => projective_residue_weight (w.sys P h_le_1176) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
        ((((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
      (fun i => sum_filtration_increments (w.sys P h_le_1176) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) := ⟨_, fun u => rfl⟩
  obtain ⟨IsRationalIsomorphismWithDenominators, hBi⟩ : ∃ IsRationalIsomorphismWithDenominators : (w.core P).W'.M.F, IsRationalIsomorphismWithDenominators = prime_power_fiber_scaling_finset_sum Finset.univ (Sum.elim
      (fun π => sum_filtration_increments (w.sys P h_le_1176) sc.n (pri_103 sc.n fun _ => 1) (E (e.lo π)))
      (fun i => sum_filtration_increments (w.sys P h_le_1176) sc.n (pri_103 sc.n fun _ => 1) (E (e (Sum.inr i))))) := ⟨_, rfl⟩
  have h_le_2518 : ∀ u, admissible_parameter (map_partial_sum u) ∧ dist (w.A.map_105 P (x u)) ((w.core P).exi_102 (B u ⊞₂ map_partial_sum u)) ≤ δ₁ := fun u => by
    rw [hB u]
    exact h_mem_399 u
  have h_le_7540 : admissible_parameter embed_doubled_index ∧ dist (w.A.map_105 P hermitian_pairing_eq_twice_norm_sq) ((w.core P).exi_102 (IsRationalIsomorphismWithDenominators ⊞₂ embed_doubled_index)) ≤ δ₁ := by
    rw [hBi]
    exact five_dimensional_bracket
  obtain ⟨zc, bounded_integral_weighted_coeff, h_arg_14316⟩ : ∃ zc : OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F,
      (∀ u, zc ((((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) = σ' • (B u ⊞₂ map_partial_sum u)) ∧
        zc OnePoint.infty = hi.toNNReal • (IsRationalIsomorphismWithDenominators ⊞₂ embed_doubled_index) := by
    refine ⟨fun v => if v = OnePoint.infty then hi.toNNReal • (IsRationalIsomorphismWithDenominators ⊞₂ embed_doubled_index) else
      Function.extend (fun u : Fin k => (((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))
        (fun u => σ' • (B u ⊞₂ map_partial_sum u)) (fun _ => 0) v, fun u => ?_, ?_⟩
    · simp only [if_neg (OnePoint.coe_ne_infty _)]
      exact hι.extend_apply _ _ u
    · exact if_pos rfl
  have h_le_7404 : ∀ v ∈ projective_residue_set P ν, ∃ h_loc_10464 : (w.core P).W'.M.F, admissible_parameter h_loc_10464 ∧
      zc v = σ' • (prime_power_fiber_scaling_finset_sum Finset.univ (Sum.elim
        (fun π => projective_residue_weight (w.sys P h_le_1176) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π)) v)
        (fun i => sum_filtration_increments (w.sys P h_le_1176) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ h_loc_10464) := by
    intro v wed_100
    rw [projective_residue_set, Finset.mem_image] at wed_100
    obtain ⟨u, -, rfl⟩ := wed_100
    exact ⟨map_partial_sum u, (h_mem_399 u).1, by rw [bounded_integral_weighted_coeff u, hB u]⟩
  have hzI : ∃ ei' : (w.core P).W'.M.F, admissible_parameter ei' ∧
      zc OnePoint.infty = hi.toNNReal • (prime_power_fiber_scaling_finset_sum Finset.univ (Sum.elim
        (fun π => sum_filtration_increments (w.sys P h_le_1176) sc.n (pri_103 sc.n fun _ => 1) (E (e.lo π)))
        (fun i => sum_filtration_increments (w.sys P h_le_1176) sc.n (pri_103 sc.n fun _ => 1) (E (e (Sum.inr i))))) ⊞₂ ei') :=
    ⟨embed_doubled_index, five_dimensional_bracket.1, by rw [h_arg_14316, hBi]⟩
  have hs' : (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ∉ insert OnePoint.infty (projective_residue_set P ν) := by
    rw [Finset.mem_insert, not_or]
    refine ⟨OnePoint.coe_ne_infty _, ?_⟩
    rw [projective_residue_set, Finset.mem_image]
    rintro ⟨v, -, wed_100⟩
    exact h_le_951 v (OnePoint.coe_injective wed_100)
  have h_loc_6445 : ∀ (a : w.A.M.F) (b : (w.core P).W'.M.F), dist (w.A.map_105 P a) ((w.core P).exi_102 b) ≤ δ₁ →
      isi_100 b ≤ isi_100 a + δ₁ := by
    intro a b hab
    rw [← (Core.preserves_pairing_and_invariant (w.core P) b b).2, ← Ari_102.DenseRationalPlaceSystem.integrality_test_map_residue P a]
    have h2 := dist_triangle ((w.core P).exi_102 b) (w.A.map_105 P a) 0
    rw [dist_comm ((w.core P).exi_102 b) (w.A.map_105 P a)] at h2
    show dist ((w.core P).exi_102 b) 0 ≤ dist (w.A.map_105 P a) 0 + δ₁
    linarith
  have h_le_3980 : ∀ (a b : w.A.M.F), isi_100 a ≤ isi_100 b + dist b a := by
    intro a b
    show dist a 0 ≤ dist b 0 + dist b a
    linarith [dist_triangle a b 0, dist_comm a b]
  have h_le_7618 : ∀ v ∈ insert OnePoint.infty (projective_residue_set P ν), isi_100 (zc v) ≤ AnalyticActionHypotheses + η + ((σ' : ℝ) + hi) * δ₁ := by
    intro v wed_100
    rw [Finset.mem_insert] at wed_100
    rcases wed_100 with rfl | wed_100
    · rw [h_arg_14316, MetricCone.gauss_valuation_smul, h_loc_19977]
      have h1 := h_loc_6445 hermitian_pairing_eq_twice_norm_sq _ h_le_7540.2
      have h3 := h_le_3980 (hi.toNNReal • hermitian_pairing_eq_twice_norm_sq) (D.z (Fin.last k))
      rw [MetricCone.gauss_valuation_smul, h_loc_19977] at h3
      have h4 := h_le_452 (Fin.last k)
      have h5 : hi * isi_100 (IsRationalIsomorphismWithDenominators ⊞₂ embed_doubled_index) ≤ hi * isi_100 hermitian_pairing_eq_twice_norm_sq + hi * δ₁ := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left h1 hlt_200
      have abv_100 : 0 ≤ (σ' : ℝ) * δ₁ := by positivity
      have h7 : ((σ' : ℝ) + hi) * δ₁ = σ' * δ₁ + hi * δ₁ := by ring
      linarith [h_loc_20039]
    · rw [projective_residue_set, Finset.mem_image] at wed_100
      obtain ⟨u, -, rfl⟩ := wed_100
      rw [bounded_integral_weighted_coeff u, MetricCone.gauss_valuation_smul]
      have h1 := h_loc_6445 (x u) _ (h_le_2518 u).2
      have h3 := h_le_3980 (σ' • x u) (D.z u.castSucc)
      rw [MetricCone.gauss_valuation_smul] at h3
      have h4 := h_le_452 u.castSucc
      have h5 : (σ' : ℝ) * isi_100 (B u ⊞₂ map_partial_sum u) ≤ σ' * isi_100 (x u) + σ' * δ₁ := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left h1 (NNReal.coe_nonneg σ')
      have abv_100 : 0 ≤ hi * δ₁ := by positivity
      have h7 : ((σ' : ℝ) + hi) * δ₁ = σ' * δ₁ + hi * δ₁ := by ring
      linarith [hDz u]
  have hwit := ExtendedRiemannHypothesis_1.BlockNormalForm.PrimeSupport_3.period_ratio_estimate w sc e st hst hle mat_106 lo hi hsupp hs1 hhi hlh σ' hσ1 h_loc_18522 P h_le_1176
    E hE (projective_residue_set P ν) h_loc_20540 (by rw [hNcard]; exact hk) zc h_le_7404 hzI _ hs' h_le_7618 (by rw [hNcard]; exact hp)
    (by rw [hNcard]; exact h_loc_22801)
  rw [hNcard] at hwit
  have h_loc_19274 : ∀ v, dist (z (projective_residue_tuple P ν v))
      ((w.core P).exi_102 (zc ((((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))) ≤
      η + ((σ' : ℝ) + hi) * δ₁ := by
    intro v
    rw [hz v, bounded_integral_weighted_coeff v, Core.map_nnreal_smul]
    have h1 := dist_triangle (w.A.map_105 P (D.z v.castSucc)) (w.A.map_105 P (σ' • x v))
      (σ' • (w.core P).exi_102 (B v ⊞₂ map_partial_sum v))
    rw [Ari_102.DenseRationalPlaceSystem.map_to_residue_field_smul_2, MetricCone.dist_smul_smul] at h1
    have h2 := w.dist_residue_map_le_1 P (D.z v.castSucc) (σ' • x v)
    rw [Ari_102.DenseRationalPlaceSystem.map_to_residue_field_smul_2] at h2
    have h3 := mul_le_mul_of_nonneg_left (h_le_2518 v).2 (NNReal.coe_nonneg σ')
    have h4 : 0 ≤ hi * δ₁ := by positivity
    have h7 : ((σ' : ℝ) + hi) * δ₁ = σ' * δ₁ + hi * δ₁ := by ring
    linarith [hDz v]
  have h_le_59 : dist (z OnePoint.infty) ((w.core P).exi_102 (zc OnePoint.infty)) ≤ η + ((σ' : ℝ) + hi) * δ₁ := by
    rw [hzi, h_arg_14316, Core.map_nnreal_smul]
    have h1 := dist_triangle (w.A.map_105 P (D.z (Fin.last k))) (w.A.map_105 P (hi.toNNReal • hermitian_pairing_eq_twice_norm_sq))
      (hi.toNNReal • (w.core P).exi_102 (IsRationalIsomorphismWithDenominators ⊞₂ embed_doubled_index))
    rw [Ari_102.DenseRationalPlaceSystem.map_to_residue_field_smul_2, MetricCone.dist_smul_smul, h_loc_19977] at h1
    have h2 := w.dist_residue_map_le_1 P (D.z (Fin.last k)) (hi.toNNReal • hermitian_pairing_eq_twice_norm_sq)
    rw [Ari_102.DenseRationalPlaceSystem.map_to_residue_field_smul_2] at h2
    have h3 := mul_le_mul_of_nonneg_left h_le_7540.2 hlt_200
    have h4 : 0 ≤ (σ' : ℝ) * δ₁ := by positivity
    have h7 : ((σ' : ℝ) + hi) * δ₁ = σ' * δ₁ + hi * δ₁ := by ring
    linarith [h_loc_20039]
  have hfin := ExtendedRiemannHypothesis_1.BlockNormalForm.auxiliary_polynomial_outside_ideal.real_place_pairing_lower_bound w P ν s zc _ hwit z h_loc_19274 h_le_59 (w.A.map_105 P y) hy
  rw [Ari_102.DenseRationalPlaceSystem.integrality_test_map_residue] at hfin
  have hsum : ∑ v ∈ insert OnePoint.infty (projective_residue_set P ν), isi_100 (zc v) ≤
      (k + 1) * (AnalyticActionHypotheses + η + ((σ' : ℝ) + hi) * δ₁) := by
    calc ∑ v ∈ insert OnePoint.infty (projective_residue_set P ν), isi_100 (zc v)
        ≤ ∑ _v ∈ insert OnePoint.infty (projective_residue_set P ν), (AnalyticActionHypotheses + η + ((σ' : ℝ) + hi) * δ₁) :=
          Finset.sum_le_sum h_le_7618
      _ = (k + 1) * (AnalyticActionHypotheses + η + ((σ' : ℝ) + hi) * δ₁) := by
          rw [Finset.sum_const, Finset.card_insert_eq_ite, if_neg h_loc_20540, hNcard, nsmul_eq_mul]
          push_cast
          ring
  have hm := mul_le_mul_of_nonneg_left hsum hδ₁
  unfold projective_residue_set at hm
  linarith

open Classical in
theorem galois_prime_family_reduction (hS : galois_field_measure_condition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ] [DecidableEq σ] (e : endpoint_order_condition Pl h_arg_11590 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) → (∀ u, (|ν u| : ℝ) ≤ H) →
    ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ (B' : characteristic_locus → Box Q) (Z : characteristic_locus → Box N), siegel_uniformization_1 (exi_114 B' Z) → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ D : weighted_atlas_transform.Data_1 w.A.M (k + 1), (∀ u : Fin k, D.g u.castSucc = gal_200 (ν u)) →
      D.g (Fin.last k) = weighted_atlas_transform.projective_point_matrix OnePoint.infty →
    ∀ η AnalyticActionHypotheses : ℝ, 0 ≤ η → η ≤ 5 * ((σ' : ℝ) + hi) → AnalyticActionHypotheses ≤ 10 * ((σ' : ℝ) + hi) * sc.T → (∀ u, isi_100 (D.z u) ≤ AnalyticActionHypotheses) →
      (∀ u : Fin k, dist (D.z u.castSucc) (σ' • (product_box_family e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν u) N).Y (exi_114 B' Z)) ≤ η) →
      dist (D.z (Fin.last k)) (hi.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (reindex_box_coordinates e Z) ⊞₂ hi.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (reindex_box_coordinates e B')) ≤ η →
    sc.ω.hol_101 (2 * (sc.T ^ c₁)⁻¹) fun P => Function.Injective (fun v => (ν v : ZMod P)) ∧
      (∀ v, (ν v : ZMod P) ≠ (s : ZMod P)) ∧
      ∀ z : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F, (∀ v, z (projective_residue_tuple P ν v) = w.A.map_105 P (D.z v.castSucc)) →
        z OnePoint.infty = w.A.map_105 P (D.z (Fin.last k)) →
        k * σ' * stage_measure_bound sc.n st + hi * aggregate_statistic e sc.n st - 2 * Fintype.card Pl -
            ((k + 1) * (η + ((σ' : ℝ) + hi) * (sc.T ^ c₁)⁻¹) * isi_100 ((siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) s).Y (fun o => combine_residue_families_1 (B' o) (Z o))) +
              (sc.T ^ c₁)⁻¹ * ((k + 1) * (AnalyticActionHypotheses + η + ((σ' : ℝ) + hi) * (sc.T ^ c₁)⁻¹))) ≤
          matrix_family_bilinear_form (finite_point_modification (P : ℕ) (insert OnePoint.infty (Finset.univ.image (projective_residue_tuple P ν))) z
            ((s : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))) (w.A.map_105 P ((siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) s).Y (fun o => combine_residue_families_1 (B' o) (Z o)))) := by
  obtain ⟨extension_set_of_finset, hL⟩ := ExtendedRiemannHypothesis_1.BlockNormalForm.PrimeConeBlocks.exists_prime_measure_threshold_1 hS c₁
  refine ⟨extension_set_of_finset + c₁ + 8, ?_⟩
  intro c hc w sc g h_loc_2635 hG Pl h_arg_11590 σ _ _ _ _ e st m l L q₀ N Q _ _ H h_loc_4613 lo hi hsupp hhi hlh J k ν h_inj_91 hk h_mem_1543
    h_arg_2908 σ' hσ1 h_loc_18522 h_loc_7430 hΛ B' Z h_mem_481 s h_le_8393 h_le_951 D h_loc_2606 h_arg_4141 η AnalyticActionHypotheses hlt_103 h_le_7212 h_le_4562 h_le_452 hDz h_loc_20039
  have hT := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have hle_120 := sc.cubic_splitting_bound
  have h_loc_6586 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have h_le_1780 : (1 : ℝ) ≤ lo := h_loc_6586.trans h_loc_18522
  have hlt_200 : (0 : ℝ) ≤ hi := by linarith
  have h_le_3913 : ∀ x : ℝ, x ≤ sc.T ^ ((1 : ℝ) / 100) → x ≤ sc.T := fun x hx => by
    have := Real.rpow_le_rpow_of_exponent_le pol_110 (show (1 : ℝ) / 100 ≤ 1 by norm_num)
    rw [Real.rpow_one] at this
    linarith
  have h_loc_19041 : (k : ℝ) ≤ sc.T := h_le_3913 _ h_mem_1543
  have hUX : siegel_uniformization_1 fun o => combine_residue_families_1 (B' o) (Z o) := siegel_uniformization_1.comp h_mem_481 combine_residue_coordinates_spec
  have h_le_2607 : sc.T ≤ (σ' : ℝ) * sc.G * sc.T := by
    have h1 : (1 : ℝ) ≤ (σ' : ℝ) * sc.G := by nlinarith
    nlinarith
  have hle_115 : sc.T ^ (c₁ + 2) ≤ sc.ω.Λ := by
    refine le_trans ?_ hΛ
    calc sc.T ^ (c₁ + 2) ≤ sc.T ^ c := pow_le_pow_right₀ pol_110 (by omega)
      _ ≤ ((σ' : ℝ) * sc.G * sc.T) ^ c := pow_le_pow_left₀ (by linarith) h_le_2607 c
  have h_loc_24408 := ExtendedRiemannHypothesis_1.BlockNormalForm.PrimeModularLog.polynomial_height_scale_bound sc.ω c₁ ν h_inj_91 s h_le_951 hT h_mem_1543 h_loc_4613.one_le_height_3 h_loc_4613.finite_measure_eq
    h_arg_2908 h_le_8393 hle_115
  have h_loc_9177 := hL c (by omega) w sc g h_loc_2635 hG e st m l L q₀ N Q H h_loc_4613 J ν h_mem_1543 h_arg_2908 s h_le_8393 B' Z h_mem_481
  refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω h_loc_9177 h_loc_24408) (two_mul _).symm.le ?_
  rintro P h_loc_14536 ⟨hl, hinj, module_condition_of_valuation_and_aut⟩
  refine ⟨hinj, module_condition_of_valuation_and_aut, fun z hz hzi => ?_⟩
  haveI : Fact (P : ℕ).Prime := ⟨P.prop⟩
  obtain ⟨-, -, h_le_8613, h_arg_4199, -, -, -, h_le_5311⟩ := id h_loc_2635.2
  have h_le_1699 : 1 ≤ g.β := (one_le_pow₀ pol_110).trans h_le_8613
  have h_mem_2083 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_1699 pol_110
  have h_loc_2631 := sc.exists_computable_growth_exponent P h_loc_14536
  have h_loc_6038 : (100 : ℝ) ≤ sc.lo := by
    have h1 : sc.T ≤ g.β * sc.T := by nlinarith
    have h2 : g.β * sc.T ≤ (g.β * sc.T) ^ c := le_self_pow₀ h_mem_2083 (by omega)
    linarith
  have h_le_1176 : 7 ≤ (P : ℕ) := by
    have : (7 : ℝ) ≤ (P : ℕ) := by linarith [h_loc_2631.1]
    exact_mod_cast this
  have h_mem_1528 : 0 ≤ sc.Y := by linarith [h_loc_2631.2]
  have hδ₁ : (sc.T ^ c₁)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ pol_110)
  have h_le_1655 : 0 ≤ (sc.T ^ c₁)⁻¹ := by positivity
  obtain ⟨hp, h_loc_22801⟩ := ExtendedRiemannHypothesis_1.BlockNormalForm.NaturalRealBounds.analytic_parameter_estimate_1 (c := c) (n := sc.n) (k := k) (p := ((P : ℕ) : ℝ)) (by omega) hT hle_120
    h_loc_6586 sc.scale_index_le h_loc_19041 hlt_200 h_loc_7430 h_le_4562 h_le_7212 hδ₁ hΛ sc.lambda_le_scale_sq h_mem_1528 (h_le_5311.trans (mul_le_mul_of_nonneg_left h_loc_2631.1 (by norm_num)))
  have hq : ∀ α, (Fintype.card σ : ℝ) * (10 * sc.Y ^ sc.n / Q α) ≤ sc.τ / 4 := by
    intro α
    have hQ := h_loc_4613.measure_family α
    have nor_101 : (g.β * sc.T) ^ 2 ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ h_mem_2083 (by omega)
    have h_loc_13118 : 0 ≤ sc.Y ^ sc.n := pow_nonneg h_mem_1528 _
    have h_lt_421 : (0 : ℝ) < Q α := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
    have hcard : (Fintype.card σ : ℝ) ≤ sc.T := h_le_3913 _ h_loc_4613.card_le
    have hτ : g.β⁻¹ ≤ sc.τ := h_loc_2635.1.2
    have h_ne_zero_1056 : (0 : ℝ) < g.β := by linarith
    have h1 : 10 * sc.Y ^ sc.n / Q α ≤ 10 / (g.β * sc.T) ^ 2 := by
      rw [div_le_div_iff₀ h_lt_421 (by positivity)]
      have : sc.Y ^ sc.n * (g.β * sc.T) ^ 2 ≤ Q α :=
        le_trans (mul_le_mul_of_nonneg_left nor_101 h_loc_13118) hQ
      linarith
    have h2 : sc.T * (10 / (g.β * sc.T) ^ 2) ≤ g.β⁻¹ / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num), inv_mul_eq_div, le_div_iff₀ h_ne_zero_1056]
      have hlo_139 : 40 ≤ g.β * sc.T := by
        have : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left (by linarith) h_le_1699
        linarith
      have key : sc.T * 10 * 4 * g.β ≤ (g.β * sc.T) ^ 2 := by
        calc sc.T * 10 * 4 * g.β = 40 * (g.β * sc.T) := by ring
          _ ≤ (g.β * sc.T) * (g.β * sc.T) := mul_le_mul_of_nonneg_right hlo_139 (by positivity)
          _ = (g.β * sc.T) ^ 2 := by ring
      linarith [key]
    calc (Fintype.card σ : ℝ) * (10 * sc.Y ^ sc.n / Q α) ≤ sc.T * (10 / (g.β * sc.T) ^ 2) :=
          mul_le_mul hcard h1 (by positivity) (by linarith)
      _ ≤ g.β⁻¹ / 4 := h2
      _ ≤ sc.τ / 4 := by linarith
  have h_loc_12064 : ∀ α, thi_100 (fun ω => exists_uniform_adjoint_residual_bound (fun o => combine_residue_families_1 (B' o) (Z o) α) ω ≠
      ∑ β, (1 : Matrix σ σ ℤ) α β * exists_uniform_adjoint_residual_bound (fun o => combine_residue_families_1 (B' o) (Z o) β) ω) ≤ sc.τ / 4 := by
    intro α
    have h0 : thi_100 (fun ω => exists_uniform_adjoint_residual_bound (fun o => combine_residue_families_1 (B' o) (Z o) α) ω ≠
        ∑ β, (1 : Matrix σ σ ℤ) α β * exists_uniform_adjoint_residual_bound (fun o => combine_residue_families_1 (B' o) (Z o) β) ω) = 0 := by
      first
        | exact Ari_102.PrimeLocalAnalysis.ResidueSums.measure_eq_zero_of_forall_not_1 (fun ω h => h (by simp [Matrix.one_apply]))
        | simp [Matrix.one_apply, pr]
    rw [h0]
    exact div_nonneg sc.tau_pos.le (by norm_num)
  obtain ⟨E, h_loc_22855, number_field_polynomial_4, -⟩ := ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.LocalMeasureComparison_1.uniform_residue_family (1 : Matrix σ σ ℤ) h_loc_14536
    (X := fun α o => combine_residue_families_1 (B' o) (Z o) α) (X' := fun α o => combine_residue_families_1 (B' o) (Z o) α) hUX h_loc_12064 hq
  have h_loc_16300 : prime_power_residue_condition_1 sc.τ E (fun α => exists_uniform_adjoint_residual_bound fun o => combine_residue_families_1 (B' o) (Z o) α) :=
    ⟨h_loc_22855, fun α => (number_field_polynomial_4 α).trans (by linarith [sc.tau_pos])⟩
  obtain ⟨hxl, h_arg_6143, uniform_points_of_field_descent⟩ := hl h_le_1176 E h_loc_16300
  have h_integrable_43 : dist (D.z (Fin.last k)) (hi.toNNReal • (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (reindex_box_coordinates e Z) ⊞₂
      witt_lift_matrix_condition w.A.toNormalizedMeasureAction (reindex_box_coordinates e B'))) ≤ η := by
    rw [MetricCone.smul_metric_cone_box]
    exact h_loc_20039
  exact ultrascale_family_weight_bound w sc e st (fun α => (J α).concatenate_intervals) h_loc_4613.le_one h_loc_4613.energy_gap_le_perturbed_norm_sq lo hi hsupp
    (fun α j μ h => ((J α).supp j μ h).1) hhi hlh σ' hσ1 h_loc_18522 P h_le_1176 E h_loc_22855 hk ν hinj s module_condition_of_valuation_and_aut
    (fun u => (product_box_family e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν u) N).Y (exi_114 B' Z))
    (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (reindex_box_coordinates e Z) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction (reindex_box_coordinates e B'))
    ((siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) s).Y (fun o => combine_residue_families_1 (B' o) (Z o))) h_le_1655 hxl h_arg_6143 uniform_points_of_field_descent D h_le_452 hDz
    h_integrable_43 hp h_loc_22801 z hz hzi

end ExtendedRiemannHypothesis_1.BlockNormalForm.PrimeResidueFamily

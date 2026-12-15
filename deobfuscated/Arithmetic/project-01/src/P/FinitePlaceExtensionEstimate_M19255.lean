module
public import P.ExistsAnalyticInverseAdd_M41324
public import P.ValuationReductionInTower_M39280
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Algebraic.Integral

public section

noncomputable section

namespace w_arith.AbelianHeights_1.Neron_1.dedekind_ideal_bound

open IsDedekindDomain NumberField finite_place_extension_bound
open scoped WithZero

public theorem finite_place_extension_estimate_1 : finite_place_extension_bound := by
  intro hloc L K _ _ _ _ g δ l w u D hl h_loc_20566 hu hfin hδ h_loc_14607
  classical
  set F := IntermediateField.adjoin L (Set.range u)
  haveI : FiniteDimensional F K := hfin
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap L K).injective
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap L F).injective
  haveI : Algebra.IsAlgebraic F K := Algebra.IsAlgebraic.of_finite F K
  obtain ⟨O, hO, h_mem_1949, hq⟩ := number_field_integrality_condition_holds_3 L K g u w hu inferInstance
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer L
  have uniformizer_ne_zero_1 : π ≠ 0 := by
    rintro rfl; rw [map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  have h_loc_19231 : w.valuation L π < 1 := by
    rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  have hrank := (hq π uniformizer_ne_zero_1 h_loc_19231).2
  have h_loc_6943 : w.valuation L (l : L) < 1 := by
    have h := (w.valuation_lt_one_iff_mem (K := L) (l : 𝓞 L)).2 h_loc_20566
    simpa using h
  have hD : ∀ j k, D j (u k) ∈ ({0, 1} : Set K) := fun j k => by
    rw [h_loc_14607]; split_ifs <;> simp
  let G : ValuationSubring F := O.comap (algebraMap F K)
  haveI : IsDiscreteValuationRing G :=
    valuation_extension_of_integer_ring u w π O hu hO h_mem_1949 uniformizer_ne_zero_1 h_loc_19231 hrank
  letI : Algebra G K := ((algebraMap F K).comp (algebraMap G F)).toAlgebra
  haveI : IsScalarTower G F K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let C := integralClosure G K
  haveI : IsDedekindDomain C := integralClosure.isDedekindDomain G F K
  haveI : IsFractionRing C K := integralClosure.isFractionRing_of_finite_extension F K
  haveI : Module.Finite G C := IsIntegralClosure.finite G F K C
  have h_loc_10218 : ∀ y : K, y ∈ F → y ∈ O → y ∈ C := fun y hy h_mem_1530 =>
    (integralClosure G K).algebraMap_mem (⟨⟨y, hy⟩, h_mem_1530⟩ : G)
  have hrange : ∀ z : K, z ∈ (algebraMap C K).range ↔ z ∈ C := fun z =>
    ⟨by rintro ⟨c, rfl⟩; exact c.2, fun hz => ⟨⟨z, hz⟩, rfl⟩⟩
  have h_loc_22460 : ∀ c : L, algebraMap L K c ∈ F := fun c => IntermediateField.algebraMap_mem F c
  have h_mem_1262 : ∀ i, u i ∈ F := fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  have h_loc_19792 : ∀ P : MvPolynomial (Fin g) L, MvPolynomial.aeval u P ∈ F := fun P => by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    exact sum_mem fun d _ => mul_mem (h_loc_22460 _) (prod_mem fun i _ => pow_mem (h_mem_1262 i) _)
  have h_mem_1046 : ∀ i, u i ∈ O := fun i => by
    have h := (hO (MvPolynomial.X i)).2 (fun d => by
      rw [MvPolynomial.coeff_X']; split_ifs <;> simp)
    rwa [MvPolynomial.aeval_X] at h
  have h_mem_1856 : ∀ P ∈ integral_polynomial_subring w g, MvPolynomial.aeval u P ∈ C := fun P hP =>
    h_loc_10218 _ (h_loc_19792 P) ((hO P).2 hP)
  have h_loc_14345 : ∀ P : MvPolynomial (Fin g) L, (∀ d, w.valuation L (P.coeff d) ≤ 1) →
      (∃ d, w.valuation L (P.coeff d) = 1) → (MvPolynomial.aeval u P)⁻¹ ∈ C := fun P hP hP1 =>
    h_loc_10218 _ (inv_mem (h_loc_19792 P)) (rank_one_valuation_extension u w π O hO uniformizer_ne_zero_1 h_loc_19231 hrank P hP hP1)
  have h_mem_690 : algebraMap L K π ∈ F := h_loc_22460 π
  have uniformizer_mem_1 : algebraMap L K π ∈ O := (h_mem_1949 π).2 h_loc_19231.le
  let h_loc_21169 : G := ⟨⟨_, h_mem_690⟩, uniformizer_mem_1⟩
  have h_mem_2265 : h_loc_21169 ∈ IsLocalRing.maximalIdeal G := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rintro ⟨v, wed_100⟩
    have h1 : ((((v⁻¹ : Gˣ) : G) : F) : K) ∈ O := ((v⁻¹ : Gˣ) : G).2
    have h2 : algebraMap L K π * ((((v⁻¹ : Gˣ) : G) : F) : K) = 1 := by
      have h := congrArg (fun z : G => ((z : F) : K)) v.mul_inv
      rw [wed_100] at h
      exact h
    have h3 : (algebraMap L K π)⁻¹ ∈ O := by
      rw [inv_eq_of_mul_eq_one_right h2]; exact h1
    rw [← map_inv₀, h_mem_1949, map_inv₀, hπ, ← WithZero.exp_neg, neg_neg,
      WithZero.exp_le_one_iff] at h3
    norm_num at h3
  have uniformizer_valuation_lt_one : ∀ v : HeightOneSpectrum C, v.valuation K (algebraMap L K π) < 1 := by
    intro v
    haveI : v.asIdeal.IsMaximal := v.isMaximal
    haveI : (v.asIdeal.under G).IsMaximal :=
      Ideal.isMaximal_under_of_isIntegral_of_isMaximal v.asIdeal
    have hmax : v.asIdeal.under G = IsLocalRing.maximalIdeal G := IsLocalRing.eq_maximalIdeal this
    have hmem : algebraMap G C h_loc_21169 ∈ v.asIdeal := by
      have h : h_loc_21169 ∈ v.asIdeal.under G := hmax ▸ h_mem_2265
      exact h
    exact (v.valuation_lt_one_iff_mem (K := K) (algebraMap G C h_loc_21169)).2 hmem
  have has_deriv_at_radial_eval : ∀ j, ∀ x ∈ C, (l : K) ^ (2 * padicValNat l δ.factorial + 2) * D j x ∈ C := by
    intro j x hx
    rw [← hrange]
    exact valuation_extension_of_basis hloc w u hl h_loc_6943 hu hfin hδ hπ C
      (fun c hc => (hrange _).2 (h_loc_10218 _ (h_loc_22460 c) ((h_mem_1949 c).2 hc)))
      (fun i => (hrange _).2 (h_loc_10218 _ (h_mem_1262 i) (h_mem_1046 i)))
      (fun P hP hP1 => (hrange _).2 (h_loc_14345 P hP hP1)) uniformizer_valuation_lt_one (D j) (hD j) ((hrange x).2 hx)
  obtain ⟨n, c, hc⟩ := Module.Finite.exists_fin (R := G) (M := C)
  have hlo_136 : ∀ z : C, ∃ a : Fin n → G, ∑ i, a i • c i = z := fun z => by
    have h : z ∈ Submodule.span G (Set.range c) := hc ▸ Submodule.mem_top
    exact (Submodule.mem_span_range_iff_exists_fun G).1 h
  have hcoe : ∀ a : Fin n → G,
      (((∑ i, a i • c i : C)) : K) = ∑ i, ((a i : F) : K) * (c i : K) := by
    intro a
    rw [AddSubmonoidClass.coe_finset_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [SetLike.val_smul, Algebra.smul_def]
    rfl
  have hgen : ∀ k : Fin n, ∃ (S : MvPolynomial (Fin g) L)
      (P : Polynomial (MvPolynomial (Fin g) L)),
      S ∈ integral_polynomial_subring w g ∧ (∃ d, w.valuation L (S.coeff d) = 1) ∧ P.Monic ∧
      (∀ i, P.coeff i ∈ integral_polynomial_subring w g) ∧
      (P.map (MvPolynomial.aeval u).toRingHom).eval (MvPolynomial.aeval u S * c k) = 0 := by
    intro k
    obtain ⟨p, projection_intertwines_matrix, hp⟩ := (mem_integralClosure_iff G K).1 (c k).2
    refine valuation_extension_of_rank_one w u O hO h_mem_1949 hπ hrank hu (p.map (algebraMap G K))
      (projection_intertwines_matrix.map _) (fun i => ?_) ?_
    · rw [Polynomial.coeff_map]; exact ⟨((p.coeff i : G) : F).2, (p.coeff i).2⟩
    · rw [Polynomial.eval_map]; exact hp
  choose S P hS hS1 h_loc_542 hPc h_le_7967 using hgen
  let b : Fin n → K := fun k => MvPolynomial.aeval u (S k) * c k
  have h_mem_1359 : ∀ k, b k ∈ C := fun k => mul_mem (h_mem_1856 _ (hS k)) (c k).2
  have h_ne_zero_275 : ∀ k, MvPolynomial.aeval u (S k) ≠ 0 := fun k =>
    aeval_ne_zero_of_unit_coeff w u hu (hS1 k)
  have h_loc_19102 : ∀ t : Fin g × Fin n, ∃ a : Fin n → G,
      (l : K) ^ (2 * padicValNat l δ.factorial + 2) * D t.1 (b t.2) =
        ∑ i, ((a i : F) : K) * (c i : K) := by
    intro t
    obtain ⟨a, ha⟩ := hlo_136 ⟨_, has_deriv_at_radial_eval t.1 _ (h_mem_1359 t.2)⟩
    exact ⟨a, by rw [← hcoe, ha]⟩
  choose a ha using h_loc_19102
  choose s p hs hs1 hp commuting_matrix_polynomial_relation using fun inu_100 : (Fin g × Fin n) × Fin n =>
    exists_primitive_valuation_polynomial w u O hO hu ((a inu_100.1 inu_100.2 : G) : F).2 (a inu_100.1 inu_100.2).2
  have h_loc_17111 : ∀ P Q : MvPolynomial (Fin g) L,
      (P ∈ integral_polynomial_subring w g ∧ ∃ d, w.valuation L (P.coeff d) = 1) →
      (Q ∈ integral_polynomial_subring w g ∧ ∃ d, w.valuation L (Q.coeff d) = 1) →
      (P * Q ∈ integral_polynomial_subring w g ∧ ∃ d, w.valuation L ((P * Q).coeff d) = 1) :=
    fun _ _ hP hQ => ⟨mul_mem hP.1 hQ.1,
      valuation_extension_of_power_mem w u O hO h_mem_1949 hπ hrank hu hP.1 hP.2 hQ.1 hQ.2⟩
  have h_loc_94 : ∀ t : Finset (Fin n), (∏ k ∈ t, S k) ∈ integral_polynomial_subring w g ∧
      ∃ d, w.valuation L ((∏ k ∈ t, S k).coeff d) = 1 := fun t =>
    valuation_extension_of_rank_one_1 w u O hO h_mem_1949 hπ hrank hu t S fun k _ => ⟨hS k, hS1 k⟩
  have h_loc_23866 : ∀ t : Finset ((Fin g × Fin n) × Fin n),
      (∏ inu_100 ∈ t, s inu_100) ∈ integral_polynomial_subring w g ∧
      ∃ d, w.valuation L ((∏ inu_100 ∈ t, s inu_100).coeff d) = 1 := fun t =>
    valuation_extension_of_rank_one_1 w u O hO h_mem_1949 hπ hrank hu t s fun inu_100 _ => ⟨hs inu_100, hs1 inu_100⟩
  obtain ⟨h, hh⟩ : ∃ h : MvPolynomial (Fin g) L, h = (∏ k, S k) * ∏ inu_100, s inu_100 := ⟨_, rfl⟩
  have h_loc_585 := hh ▸ h_loc_17111 _ _ (h_loc_94 Finset.univ) (h_loc_23866 Finset.univ)
  have h_loc_16552 : ∀ k,
      (MvPolynomial.aeval u (S k))⁻¹ ∈ local_parameter_subring w u (MvPolynomial.aeval u h) b := by
    intro k
    have h_mem_588 := h_loc_17111 _ _ (h_loc_94 (Finset.univ.erase k)) (h_loc_23866 Finset.univ)
    have e : h = S k * ((∏ k' ∈ Finset.univ.erase k, S k') * ∏ inu_100, s inu_100) := by
      rw [hh, ← mul_assoc, Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
    rw [e]
    exact inv_aeval_mem_of_product w u b _ _ h_mem_588.1 (aeval_ne_zero_of_unit_coeff w u hu h_mem_588.2)
  have h_mem_1348 : ∀ inu_100, (MvPolynomial.aeval u (s inu_100))⁻¹ ∈
      local_parameter_subring w u (MvPolynomial.aeval u h) b := by
    intro inu_100
    have h_mem_588 := h_loc_17111 _ _ (h_loc_94 Finset.univ) (h_loc_23866 (Finset.univ.erase inu_100))
    have e : h = s inu_100 * ((∏ k, S k) * ∏ h_loc_21372 ∈ Finset.univ.erase inu_100, s h_loc_21372) := by
      rw [hh, ← Finset.mul_prod_erase Finset.univ s (Finset.mem_univ inu_100)]; ring
    rw [e]
    exact inv_aeval_mem_of_product w u b _ _ h_mem_588.1 (aeval_ne_zero_of_unit_coeff w u hu h_mem_588.2)
  have hcb : ∀ i, (c i : K) = (MvPolynomial.aeval u (S i))⁻¹ * b i := fun i => by
    simp only [b]; field_simp [h_ne_zero_275 i]
  refine ⟨h, n, b, P, h_loc_585.1, h_loc_585.2, aeval_ne_zero_of_unit_coeff w u hu h_loc_585.2,
    fun k => ⟨h_loc_542 k, fun i => hPc k i, h_le_7967 k⟩, ?_, ?_⟩
  ·
    intro x
    have h_loc_20942 : IsAlgebraic G x :=
      (IsFractionRing.isAlgebraic_iff G F K).2 (Algebra.IsAlgebraic.isAlgebraic x)
    obtain ⟨y, hy0, hyx⟩ := h_loc_20942.exists_integral_multiple
    obtain ⟨a', ha'⟩ := hlo_136 ⟨_, hyx⟩
    have hlo_123 : ((y : F) : K) ≠ 0 := fun h0 => hy0 (Subtype.ext (Subtype.ext h0))
    have ex : x = ((y : F) : K)⁻¹ * ∑ i, ((a' i : F) : K) * (c i : K) := by
      rw [← hcoe, ha']
      change x = _ * (y • x)
      rw [Algebra.smul_def]
      change x = ((y : F) : K)⁻¹ * (((y : F) : K) * x)
      field_simp
    change represents_fraction _ x
    rw [ex]
    have h_loc_2212 : ∀ z : G,
        represents_fraction (local_parameter_subring w u (MvPolynomial.aeval u h) b) ((z : F) : K) := by
      intro z
      obtain ⟨sz, dependent_pair_germ_bound, log_height_le_of_size_bound, h_loc_11426, hpz, h_lt_176⟩ := exists_primitive_valuation_polynomial w u O hO hu ((z : F)).2 z.2
      exact ⟨_, aeval_mem_valuation_locus w u _ b hpz, _, aeval_mem_valuation_locus w u _ b log_height_le_of_size_bound,
        aeval_ne_zero_of_unit_coeff w u hu h_loc_11426, h_lt_176⟩
    refine (h_loc_2212 y).exi_104.mul (represents_fraction.pol_100 _ _ fun i _ => (h_loc_2212 (a' i)).mul ?_)
    exact ⟨b i, generator_mem_height_one_ring w u _ b i, _, aeval_mem_valuation_locus w u _ b (hS i), h_ne_zero_275 i,
      mul_comm _ _⟩
  ·
    intro j k
    rw [show D j (b k) = D (j, k).1 (b (j, k).2) from rfl, ha (j, k)]
    refine Subring.sum_mem _ fun i _ => ?_
    have finite_family_of_valuation_bound : MvPolynomial.aeval u (s ((j, k), i)) ≠ 0 :=
      aeval_ne_zero_of_unit_coeff w u hu (hs1 ((j, k), i))
    have e1 : ((a (j, k) i : F) : K) =
        MvPolynomial.aeval u (p ((j, k), i)) * (MvPolynomial.aeval u (s ((j, k), i)))⁻¹ := by
      rw [← commuting_matrix_polynomial_relation ((j, k), i)]; field_simp
    rw [e1, hcb i]
    exact mul_mem (mul_mem (aeval_mem_valuation_locus w u _ b (hp _)) (h_mem_1348 _))
      (mul_mem (h_loc_16552 i) (generator_mem_height_one_ring w u _ b i))

end w_arith.AbelianHeights_1.Neron_1.dedekind_ideal_bound

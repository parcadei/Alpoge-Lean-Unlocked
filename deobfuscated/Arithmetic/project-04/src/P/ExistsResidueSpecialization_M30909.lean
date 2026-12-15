module
public import P.MemPeriodSubsetIff_M24537
public import P.WeierstrassPLatticeExpansion_M73581
public import P.LinearFactorProductMonic_M00406
public import P.MonicEvenOddDegreeRelation_M40838
public import P.DiscriminantRatioValuationLowerBound_M80300
import P.SharpSzpiroConjectureHolds_M47446
import P.HalfPeriodCubicEqZero_M83996
import P.FiniteSubmoduleProperty_M97068

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

section GradedCoefficientSystem

variable {K : Type*} [Field K] (v : Valuation K ℝ≥0)

private noncomputable def exists_residue_specialization (x : K) : IsLocalRing.ResidueField v.valuationSubring :=
  if h : x ∈ v.valuationSubring then IsLocalRing.residue _ ⟨x, h⟩ else 0

private lemma specialization_eq_residue {x : K} (h : x ∈ v.valuationSubring) :
    exists_residue_specialization v x = IsLocalRing.residue _ ⟨x, h⟩ := by
  simp only [exists_residue_specialization, h, ↓reduceDIte]

private lemma residue_specialization_add {x y : K} (hx : x ∈ v.valuationSubring) (hy : y ∈ v.valuationSubring) :
    exists_residue_specialization v (x + y) = exists_residue_specialization v x + exists_residue_specialization v y := by
  rw [specialization_eq_residue v (add_mem hx hy), specialization_eq_residue v hx, specialization_eq_residue v hy, ← map_add]; rfl

private lemma residue_specialization_sub {x y : K} (hx : x ∈ v.valuationSubring) (hy : y ∈ v.valuationSubring) :
    exists_residue_specialization v (x - y) = exists_residue_specialization v x - exists_residue_specialization v y := by
  rw [specialization_eq_residue v (sub_mem hx hy), specialization_eq_residue v hx, specialization_eq_residue v hy, ← map_sub]; rfl

private lemma residue_specialization_mul {x y : K} (hx : x ∈ v.valuationSubring) (hy : y ∈ v.valuationSubring) :
    exists_residue_specialization v (x * y) = exists_residue_specialization v x * exists_residue_specialization v y := by
  rw [specialization_eq_residue v (mul_mem hx hy), specialization_eq_residue v hx, specialization_eq_residue v hy, ← map_mul]; rfl

private lemma residue_frobenius_iterate {x : K} (hx : x ∈ v.valuationSubring) (n : ℕ) :
    exists_residue_specialization v (x ^ n) = exists_residue_specialization v x ^ n := by
  rw [specialization_eq_residue v (pow_mem hx n), specialization_eq_residue v hx, ← map_pow]; rfl

private lemma specialization_eq_one_iff : exists_residue_specialization v (1 : K) = 1 := by
  rw [specialization_eq_residue v (one_mem _), ← map_one (IsLocalRing.residue v.valuationSubring)]; rfl

private lemma specialization_sum {ι : Type*} (s : Finset ι) (f : ι → K)
    (hf : ∀ t ∈ s, f t ∈ v.valuationSubring) : exists_residue_specialization v (∑ t ∈ s, f t) = ∑ t ∈ s, exists_residue_specialization v (f t) := by
  rw [specialization_eq_residue v (sum_mem hf)]
  have : (⟨∑ t ∈ s, f t, sum_mem hf⟩ : v.valuationSubring) =
      ∑ t ∈ s.attach, ⟨f t, hf t t.2⟩ := Subtype.ext (by simp [Finset.sum_attach s f])
  rw [this, map_sum, ← Finset.sum_attach s (fun t ↦ exists_residue_specialization v (f t))]
  exact Finset.sum_congr rfl fun t _ ↦ (specialization_eq_residue v (hf t t.2)).symm

private lemma is_unit_of_valuation_eq_one_1 {x : K} (h : v x = 1) :
    IsUnit (⟨x, (v.mem_valuationSubring_iff x).2 h.le⟩ : v.valuationSubring) := by
  have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at h
  exact (Units.mkOfMulEqOne _ ⟨x⁻¹, (v.mem_valuationSubring_iff _).2 (by simp [h])⟩
    (Subtype.ext (mul_inv_cancel₀ hx0))).isUnit

private lemma residue_specialization_ne_zero {x : K} (h : v x = 1) : exists_residue_specialization v x ≠ 0 := by
  rw [specialization_eq_residue v ((v.mem_valuationSubring_iff x).2 h.le)]
  exact (IsLocalRing.residue_ne_zero_iff_isUnit _).2 (is_unit_of_valuation_eq_one_1 v h)

private lemma residue_quotient_eq_zero {x : K} (h : v x < 1) : exists_residue_specialization v x = 0 := by
  rw [specialization_eq_residue v ((v.mem_valuationSubring_iff x).2 h.le)]
  by_contra eva_108
  obtain ⟨u, hu⟩ := ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 eva_108).exists_right_inv
  have h1 : v x * v (u : K) = 1 := by
    simpa using congrArg (fun y : v.valuationSubring ↦ v (y : K)) hu
  have hu1 : v (u : K) ≤ 1 := u.2
  exact absurd h1 ((mul_le_of_le_one_right zero_le hu1).trans_lt h).ne

private lemma residue_specialization_div {x y : K} (hx : x ∈ v.valuationSubring) (hy : v y = 1) :
    exists_residue_specialization v (x / y) = exists_residue_specialization v x / exists_residue_specialization v y := by
  have hy0 : y ≠ 0 := fun h0 ↦ by simp [h0] at hy
  have hxy : x / y ∈ v.valuationSubring := by
    rw [Valuation.mem_valuationSubring_iff, map_div₀, hy, div_one]; exact hx
  rw [eq_div_iff (residue_specialization_ne_zero v hy), ← residue_specialization_mul v hxy ((v.mem_valuationSubring_iff y).2 hy.le),
    div_mul_cancel₀ x hy0]

private lemma div_mem_valuation_subring_of_value_one {x y : K} (hx : x ∈ v.valuationSubring) (hy : v y = 1) :
    x / y ∈ v.valuationSubring := by
  rw [Valuation.mem_valuationSubring_iff, map_div₀, hy, div_one]; exact hx

private lemma finite_expression_integral {ι : Type*} (a c d : ι → K) (s : Finset ι) (x : K)
    (ha : ∀ t ∈ s, a t ∈ v.valuationSubring) (hc : ∀ t ∈ s, c t ∈ v.valuationSubring)
    (hd : ∀ t ∈ s, d t ∈ v.valuationSubring) (hx : x ∈ v.valuationSubring)
    (hxa : ∀ t ∈ s, v (x - a t) = 1) :
    finite_rational_expression a c d s x ∈ v.valuationSubring ∧
      exists_residue_specialization v (finite_rational_expression a c d s x) = finite_rational_expression (fun t ↦ exists_residue_specialization v (a t)) (fun t ↦ exists_residue_specialization v (c t))
        (fun t ↦ exists_residue_specialization v (d t)) s (exists_residue_specialization v x) := by
  have hT : ∀ t ∈ s, c t / (x - a t) ^ 2 + d t / (x - a t) ∈ v.valuationSubring ∧
      exists_residue_specialization v (c t / (x - a t) ^ 2 + d t / (x - a t)) =
        exists_residue_specialization v (c t) / (exists_residue_specialization v x - exists_residue_specialization v (a t)) ^ 2 + exists_residue_specialization v (d t) / (exists_residue_specialization v x - exists_residue_specialization v (a t)) := by
    intro t ht
    have h1 := hxa t ht
    have h2 : v ((x - a t) ^ 2) = 1 := by rw [map_pow, h1, one_pow]
    have m1 := div_mem_valuation_subring_of_value_one v (hc t ht) h2
    have dot_product_singleton_words := div_mem_valuation_subring_of_value_one v (hd t ht) h1
    refine ⟨add_mem m1 dot_product_singleton_words, ?_⟩
    rw [residue_specialization_add v m1 dot_product_singleton_words, residue_specialization_div v (hc t ht) h2, residue_specialization_div v (hd t ht) h1,
      residue_frobenius_iterate v (sub_mem hx (ha t ht)), residue_specialization_sub v hx (ha t ht)]
  have hS := sum_mem fun t ht ↦ (hT t ht).1
  simp only [finite_rational_expression]
  refine ⟨add_mem hx hS, ?_⟩
  rw [residue_specialization_add v hx hS, specialization_sum v s _ fun t ht ↦ (hT t ht).1]
  exact congrArg _ (Finset.sum_congr rfl fun t ht ↦ (hT t ht).2)

end GradedCoefficientSystem

private noncomputable def toK (K : Subfield ℂ) (w : ℂ) : K := if h : w ∈ K then ⟨w, h⟩ else 0

private lemma subfield_coe_of_nat {K : Subfield ℂ} (n : ℕ) [n.AtLeastTwo] :
    ((no_index (OfNat.ofNat n) : K) : ℂ) = OfNat.ofNat n := rfl

private lemma to_subfield_of_mem {K : Subfield ℂ} {w : ℂ} (h : w ∈ K) : toK K w = ⟨w, h⟩ := by
  simp [toK, h]

private lemma coe_to_subfield {K : Subfield ℂ} {w : ℂ} (h : w ∈ K) : (toK K w : ℂ) = w := by
  simp [toK, h]

private lemma coe_finite_expression {K : Subfield ℂ} (a c d : ℂ → K) (s : Finset ℂ) (x : K) :
    ((finite_rational_expression a c d s x : K) : ℂ) = finite_rational_expression (fun t ↦ (a t : ℂ)) (fun t ↦ (c t : ℂ))
      (fun t ↦ (d t : ℂ)) s x := by
  simp [finite_rational_expression]

private lemma finite_expression_congr {ι k : Type*} [Field k] {a c d a' c' d' : ι → k} {s : Finset ι} (x : k)
    (h : ∀ t ∈ s, a t = a' t ∧ c t = c' t ∧ d t = d' t) :
    finite_rational_expression a c d s x = finite_rational_expression a' c' d' s x := by
  simp only [finite_rational_expression]
  refine congrArg _ (Finset.sum_congr rfl fun t ht ↦ ?_)
  obtain ⟨h1, h2, h3⟩ := h t ht
  rw [h1, h2, h3]

private lemma weierstrass_p_eq_of_congruent_up_to_sign (M : PeriodPair) {t u : ℂ}
    (h : t - u ∈ M.lattice ∨ t + u ∈ M.lattice) : M.weierstrassP t = M.weierstrassP u := by
  rcases h with h | h
  · have e : M.weierstrassP (u + (t - u)) = M.weierstrassP u := M.weierstrassP_add_coe u ⟨t - u, h⟩
    rwa [add_sub_cancel] at e
  · have e : M.weierstrassP (-u + (t + u)) = M.weierstrassP (-u) :=
      M.weierstrassP_add_coe (-u) ⟨t + u, h⟩
    rwa [show -u + (t + u) = t by ring, M.weierstrassP_neg] at e


private structure LocalFieldTower (M : PeriodPair) (K : Subfield ℂ) (v : Valuation K ℝ≥0) (m : ℕ) :
    Prop where
  h2 : v 2 = 1
  h3 : v 3 = 1
  hg₂ : M.g₂ ∈ K
  hg₃ : M.g₃ ∈ K
  hv₂ : v ⟨M.g₂, hg₂⟩ ≤ 1
  valuation_third_le_one : v ⟨M.g₃, hg₃⟩ ≤ 1
  hΔ : period_invariant M = 1
  hm0 : 0 < m
  hm : v (m : K) = 1
  hK : ∀ z, (m : ℂ) * z ∈ M.lattice → z ∉ M.lattice →
    M.weierstrassP z ∈ K ∧ M.derivWeierstrassP z ∈ K

private noncomputable def elimination_ideal (M : PeriodPair) (K : Subfield ℂ) (t : ℂ) : K :=
  toK K (M.weierstrassP t)

private noncomputable def period_field_value (M : PeriodPair) (K : Subfield ℂ) (t : ℂ) : K :=
  (4 * elimination_ideal M K t ^ 3 - toK K M.g₂ * elimination_ideal M K t - toK K M.g₃) / 2

private noncomputable def map_polynomial_coefficients_2 (M : PeriodPair) (K : Subfield ℂ) (t : ℂ) : K :=
  (12 * elimination_ideal M K t ^ 2 - toK K M.g₂) / 4

section Torsion

variable {M : PeriodPair} {K : Subfield ℂ} {v : Valuation K ℝ≥0} {m : ℕ}

private lemma coe_elimination_ideal (H : LocalFieldTower M K v m) {t : ℂ} (htm : (m : ℂ) * t ∈ M.lattice)
    (ht : t ∉ M.lattice) : (elimination_ideal M K t : ℂ) = M.weierstrassP t :=
  coe_to_subfield (H.hK t htm ht).1

private lemma elimination_value_mem_valuation_subring (H : LocalFieldTower M K v m) {t : ℂ} (htm : (m : ℂ) * t ∈ M.lattice)
    (ht : t ∉ M.lattice) : elimination_ideal M K t ∈ v.valuationSubring :=
  torsion_integrality_of_integral_invariants M K v H.h2 H.hg₂ H.hg₃ H.hv₂ H.valuation_third_le_one H.hm H.hK
    (a := ⟨t, htm⟩) ht

private lemma valuation_elimination_difference (H : LocalFieldTower M K v m) {t u : ℂ} (htm : (m : ℂ) * t ∈ M.lattice)
    (ht : t ∉ M.lattice) (hum : (m : ℂ) * u ∈ M.lattice) (hu : u ∉ M.lattice)
    (h₁ : t - u ∉ M.lattice) (h₂ : t + u ∉ M.lattice) : v (elimination_ideal M K t - elimination_ideal M K u) = 1 :=
  torsion_valuation_of_unit_discriminant M K v H.h2 H.hg₂ H.hg₃ H.hv₂ H.valuation_third_le_one H.hΔ H.hm H.hK
    (a := ⟨t, htm⟩) (b := ⟨u, hum⟩) ht hu h₁ h₂

private lemma elimination_eq_of_congruent_up_to_sign (M : PeriodPair) (K : Subfield ℂ) {t u : ℂ}
    (h : t - u ∈ M.lattice ∨ t + u ∈ M.lattice) : elimination_ideal M K t = elimination_ideal M K u := by
  simp only [elimination_ideal, weierstrass_p_eq_of_congruent_up_to_sign M h]

private lemma residue_eq_iff_congruent_up_to_sign (H : LocalFieldTower M K v m) {t u : ℂ} (htm : (m : ℂ) * t ∈ M.lattice)
    (ht : t ∉ M.lattice) (hum : (m : ℂ) * u ∈ M.lattice) (hu : u ∉ M.lattice) :
    exists_residue_specialization v (elimination_ideal M K t) = exists_residue_specialization v (elimination_ideal M K u) ↔ t - u ∈ M.lattice ∨ t + u ∈ M.lattice := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [elimination_eq_of_congruent_up_to_sign M K h]⟩
  by_contra hn
  push Not at hn
  apply residue_specialization_ne_zero v (valuation_elimination_difference H htm ht hum hu hn.1 hn.2)
  rw [residue_specialization_sub v (elimination_value_mem_valuation_subring H htm ht) (elimination_value_mem_valuation_subring H hum hu), h, sub_self]

private lemma g_two_mem_valuation_subring (H : LocalFieldTower M K v m) : toK K M.g₂ ∈ v.valuationSubring := by
  rw [to_subfield_of_mem H.hg₂]; exact H.hv₂

private lemma cubic_invariant_mem_valuation_subring (H : LocalFieldTower M K v m) : toK K M.g₃ ∈ v.valuationSubring := by
  rw [to_subfield_of_mem H.hg₃]; exact H.valuation_third_le_one

private lemma valuation_four_of_valuation_two (H : LocalFieldTower M K v m) : v (4 : K) = 1 := by
  rw [show (4 : K) = 2 * 2 by norm_num, map_mul, H.h2, one_mul]

private lemma torsion_period_value_integral (H : LocalFieldTower M K v m) {t : ℂ} (htm : (m : ℂ) * t ∈ M.lattice)
    (ht : t ∉ M.lattice) : period_field_value M K t ∈ v.valuationSubring := by
  have hx := elimination_value_mem_valuation_subring H htm ht
  refine div_mem_valuation_subring_of_value_one v (sub_mem (sub_mem (mul_mem (ofNat_mem _ 4) (pow_mem hx 3))
    (mul_mem (g_two_mem_valuation_subring H) hx)) (cubic_invariant_mem_valuation_subring H)) H.h2

private lemma torsion_coefficient_integral (H : LocalFieldTower M K v m) {t : ℂ} (htm : (m : ℂ) * t ∈ M.lattice)
    (ht : t ∉ M.lattice) : map_polynomial_coefficients_2 M K t ∈ v.valuationSubring := by
  have hx := elimination_value_mem_valuation_subring H htm ht
  exact div_mem_valuation_subring_of_value_one v (sub_mem (mul_mem (ofNat_mem _ 12) (pow_mem hx 2)) (g_two_mem_valuation_subring H))
    (valuation_four_of_valuation_two H)

private lemma torsion_reductions_not_both_zero (H : LocalFieldTower M K v m) {t : ℂ} (htm : (m : ℂ) * t ∈ M.lattice)
    (ht : t ∉ M.lattice) : exists_residue_specialization v (period_field_value M K t) ≠ 0 ∨ exists_residue_specialization v (map_polynomial_coefficients_2 M K t) ≠ 0 := by
  by_cases h2t : 2 * t ∈ M.lattice
  · right
    apply residue_specialization_ne_zero v
    have h := torsion_estimate_of_unit_discriminant M K v H.h2 H.hg₂ H.hg₃ H.hv₂ H.valuation_third_le_one H.hΔ H.hK
      (a := ⟨t, htm⟩) ht h2t
    rw [map_polynomial_coefficients_2, map_div₀, valuation_four_of_valuation_two H, div_one, to_subfield_of_mem H.hg₂]
    exact h
  · left
    apply residue_specialization_ne_zero v
    have hY := torsion_reduction_of_unit_discriminant M K v H.h2 H.hg₂ H.hg₃ H.hv₂ H.valuation_third_le_one H.hΔ H.hm
      H.hK (a := ⟨t, htm⟩) ht h2t
    have h_exists_169 : (period_index_field_element M K m ⟨t, htm⟩ : ℂ) = M.derivWeierstrassP t := by
      simp [period_index_field_element, (H.hK t htm ht).2]
    have hnum : 4 * elimination_ideal M K t ^ 3 - toK K M.g₂ * elimination_ideal M K t - toK K M.g₃ =
        period_index_field_element M K m ⟨t, htm⟩ ^ 2 := by
      apply Subtype.ext
      push_cast
      rw [h_exists_169, coe_elimination_ideal H htm ht, coe_to_subfield H.hg₂, coe_to_subfield H.hg₃, M.derivWeierstrassP_sq t ht]
      rfl
    rw [period_field_value, map_div₀, H.h2, div_one, hnum, map_pow, hY, one_pow]

end Torsion

section h_arg_7793

variable {M : PeriodPair} {K : Subfield ℂ} {v : Valuation K ℝ≥0} {m : ℕ} {Λ : PeriodPair}
  {s : Finset ℂ}

private lemma torsion_multiple_mem_lattice (hs : period_representatives M Λ s) (hms : s.card + 1 ∣ m) {t : ℂ}
    (ht : t ∈ s) : (m : ℂ) * t ∈ M.lattice ∧ t ∉ M.lattice := by
  refine ⟨?_, (hs.2.1 t ht).2⟩
  obtain ⟨q, hq⟩ := hms
  have h := M.lattice.smul_mem (q : ℤ) (finite_submodule_property M Λ s hs t (hs.2.1 t ht).1)
  rw [zsmul_eq_mul] at h
  convert h using 1
  rw [hq]
  push_cast
  ring

private noncomputable def period_field_element (M : PeriodPair) (K : Subfield ℂ) (s : Finset ℂ) : K :=
  toK K M.g₂ + ∑ t ∈ s, (60 * elimination_ideal M K t ^ 2 - 5 * toK K M.g₂)

private noncomputable def period_field_coefficient (M : PeriodPair) (K : Subfield ℂ) (s : Finset ℂ) : K :=
  toK K M.g₃ + ∑ t ∈ s, (140 * elimination_ideal M K t ^ 3 - 21 * toK K M.g₂ * elimination_ideal M K t - 14 * toK K M.g₃)

private lemma coe_quadratic_lattice_invariant (H : LocalFieldTower M K v m) (hs : period_representatives M Λ s) (hms : s.card + 1 ∣ m) :
    (period_field_element M K s : ℂ) = Λ.g₂ := by
  rw [g_two_overlattice hs, period_field_element]
  push_cast
  rw [coe_to_subfield H.hg₂]
  refine congrArg _ (Finset.sum_congr rfl fun t ht ↦ ?_)
  obtain ⟨htm, ht'⟩ := torsion_multiple_mem_lattice hs hms ht
  rw [coe_elimination_ideal H htm ht']
  rfl

private lemma coe_cubic_lattice_invariant (H : LocalFieldTower M K v m) (hs : period_representatives M Λ s)
    (hms : s.card + 1 ∣ m) : (period_field_coefficient M K s : ℂ) = Λ.g₃ := by
  rw [g_three_overlattice hs, period_field_coefficient]
  push_cast
  rw [coe_to_subfield H.hg₃]
  refine congrArg _ (Finset.sum_congr rfl fun t ht ↦ ?_)
  obtain ⟨htm, ht'⟩ := torsion_multiple_mem_lattice hs hms ht
  rw [coe_elimination_ideal H htm ht', coe_to_subfield H.hg₂]
  rfl

private lemma period_sum_integral (H : LocalFieldTower M K v m) (hs : period_representatives M Λ s) (hms : s.card + 1 ∣ m) :
    period_field_element M K s ∈ v.valuationSubring := by
  refine add_mem (g_two_mem_valuation_subring H) (sum_mem fun t ht ↦ ?_)
  obtain ⟨htm, ht'⟩ := torsion_multiple_mem_lattice hs hms ht
  exact sub_mem (mul_mem (ofNat_mem _ 60) (pow_mem (elimination_value_mem_valuation_subring H htm ht') 2))
    (mul_mem (ofNat_mem _ 5) (g_two_mem_valuation_subring H))

private lemma period_invariant_integral (H : LocalFieldTower M K v m) (hs : period_representatives M Λ s)
    (hms : s.card + 1 ∣ m) : period_field_coefficient M K s ∈ v.valuationSubring := by
  refine add_mem (cubic_invariant_mem_valuation_subring H) (sum_mem fun t ht ↦ ?_)
  obtain ⟨htm, ht'⟩ := torsion_multiple_mem_lattice hs hms ht
  have hx := elimination_value_mem_valuation_subring H htm ht'
  exact sub_mem (sub_mem (mul_mem (ofNat_mem _ 140) (pow_mem hx 3))
    (mul_mem (mul_mem (ofNat_mem _ 21) (g_two_mem_valuation_subring H)) hx)) (mul_mem (ofNat_mem _ 14) (cubic_invariant_mem_valuation_subring H))

private noncomputable def lattice_sum_field_element (M : PeriodPair) (K : Subfield ℂ) (s : Finset ℂ) (z : ℂ) : K :=
  finite_rational_expression (elimination_ideal M K) (period_field_value M K) (map_polynomial_coefficients_2 M K) s (elimination_ideal M K z)

private lemma valuation_coordinate_difference_eq_one (H : LocalFieldTower M K v m) (hs : period_representatives M Λ s)
    (hms : s.card + 1 ∣ m) {z : ℂ} (h_le_1494 : (m : ℂ) * z ∈ M.lattice) (hz : z ∉ Λ.lattice) {t : ℂ}
    (ht : t ∈ s) : v (elimination_ideal M K z - elimination_ideal M K t) = 1 := by
  obtain ⟨htm, ht'⟩ := torsion_multiple_mem_lattice hs hms ht
  have h_loc_5312 := (hs.2.1 t ht).1
  exact valuation_elimination_difference H h_le_1494 (fun h ↦ hz (hs.1 h)) htm ht'
    (fun h ↦ hz (by simpa using add_mem (hs.1 h) h_loc_5312))
    (fun h ↦ hz (by simpa using sub_mem (hs.1 h) h_loc_5312))

private lemma coe_period_sum_eq_weierstrass_p (H : LocalFieldTower M K v m) (hs : period_representatives M Λ s)
    (hms : s.card + 1 ∣ m) {z : ℂ} (h_le_1494 : (m : ℂ) * z ∈ M.lattice) (hz : z ∉ Λ.lattice) :
    (lattice_sum_field_element M K s z : ℂ) = Λ.weierstrassP z := by
  have h_le_8236 : z ∉ M.lattice := fun h ↦ hz (hs.1 h)
  have eva_108 : ∀ t ∈ s, M.weierstrassP z ≠ M.weierstrassP t := fun t ht h ↦ by
    have wed_100 := valuation_coordinate_difference_eq_one H hs hms h_le_1494 hz ht
    rw [show elimination_ideal M K z = elimination_ideal M K t by simp only [elimination_ideal, h], sub_self, map_zero] at wed_100
    exact zero_ne_one wed_100
  rw [weierstrass_p_lattice_expansion hs h_le_8236 eva_108, lattice_sum_field_element, coe_finite_expression, coe_elimination_ideal H h_le_1494 h_le_8236]
  refine finite_expression_congr _ fun t ht ↦ ?_
  obtain ⟨htm, ht'⟩ := torsion_multiple_mem_lattice hs hms ht
  refine ⟨coe_elimination_ideal H htm ht', ?_, ?_⟩
  · rw [period_field_value]
    push_cast
    rw [coe_elimination_ideal H htm ht', coe_to_subfield H.hg₂, coe_to_subfield H.hg₃]
    rfl
  · rw [map_polynomial_coefficients_2]
    push_cast
    rw [coe_elimination_ideal H htm ht', coe_to_subfield H.hg₂]
    rfl

private lemma residue_specialization_period_sum (H : LocalFieldTower M K v m) (hs : period_representatives M Λ s)
    (hms : s.card + 1 ∣ m) {z : ℂ} (h_le_1494 : (m : ℂ) * z ∈ M.lattice) (hz : z ∉ Λ.lattice) :
    lattice_sum_field_element M K s z ∈ v.valuationSubring ∧ exists_residue_specialization v (lattice_sum_field_element M K s z) =
      finite_rational_expression (fun t ↦ exists_residue_specialization v (elimination_ideal M K t)) (fun t ↦ exists_residue_specialization v (period_field_value M K t)) (fun t ↦ exists_residue_specialization v (map_polynomial_coefficients_2 M K t)) s
        (exists_residue_specialization v (elimination_ideal M K z)) :=
  finite_expression_integral v _ _ _ s _
    (fun _ ht ↦ elimination_value_mem_valuation_subring H (torsion_multiple_mem_lattice hs hms ht).1 (torsion_multiple_mem_lattice hs hms ht).2)
    (fun _ ht ↦ torsion_period_value_integral H (torsion_multiple_mem_lattice hs hms ht).1 (torsion_multiple_mem_lattice hs hms ht).2)
    (fun _ ht ↦ torsion_coefficient_integral H (torsion_multiple_mem_lattice hs hms ht).1 (torsion_multiple_mem_lattice hs hms ht).2)
    (elimination_value_mem_valuation_subring H h_le_1494 fun h ↦ hz (hs.1 h)) fun _ ht ↦ valuation_coordinate_difference_eq_one H hs hms h_le_1494 hz ht

end h_arg_7793

private lemma rational_function_eq_auxiliary_div_product {ι k : Type*} [Field k] (a c d : ι → k) (s : Finset ι) {x : k}
    (hx : ∀ t ∈ s, x ≠ a t) : (linear_factor_product a s).eval x ≠ 0 ∧
      finite_rational_expression a c d s x = (auxiliary_polynomial_of_finset a c d s).eval x / (linear_factor_product a s).eval x := by
  have hD : (linear_factor_product a s).eval x ≠ 0 := by
    simp only [linear_factor_product, eval_prod, eval_pow, eval_sub, eval_X, eval_C]
    exact Finset.prod_ne_zero_iff.2 fun t ht ↦ pow_ne_zero _ (sub_ne_zero.2 (hx t ht))
  exact ⟨hD, by rw [eval_hermite_eq_product_mul a c d s hx, mul_div_cancel_left₀ _ hD]⟩

private lemma exists_small_exponent_valuation_bound {K : Subfield ℂ} (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (h3 : v 3 = 1) {G₂ G₃ : K} (hG₂ : v G₂ ≤ 1) (h_loc_14710 : v G₃ ≤ 1) (hD : G₂ ^ 3 - 27 * G₃ ^ 2 ≠ 0) :
    ∃ (k₀ : Fin 3) (e : ℕ) (C : K → K → K), 0 < e ∧ e ≤ 3 ∧ 1 ≤ v (C G₂ G₃) ∧
      ∀ (Λ : PeriodPair) (g₂ g₃ w : K) (z : ℂ), (g₂ : ℂ) = Λ.g₂ → (g₃ : ℂ) = Λ.g₃ →
        (w : ℂ) = Λ.weierstrassP z → period_function k₀ Λ z = ((C g₂ g₃ * w ^ e : K) : ℂ) := by
  rcases discriminant_ratio_valuation_lower_bound v h2 h3 hG₂ h_loc_14710 hD with h | h
  · refine ⟨1, 2, fun g₂ g₃ ↦ (12 * g₂) ^ 2 / (((12 * g₂) ^ 3 - (216 * g₃) ^ 2) / 1728), by norm_num,
      by norm_num, h, fun Λ g₂ g₃ w z hg₂ hg₃ hw ↦ ?_⟩
    simp only [period_function]
    push_cast [subfield_coe_of_nat]
    rw [hg₂, hg₃, hw]
    ring
  · refine ⟨2, 3, fun g₂ g₃ ↦ 216 * g₃ / (((12 * g₂) ^ 3 - (216 * g₃) ^ 2) / 1728), by norm_num,
      le_rfl, h, fun Λ g₂ g₃ w z hg₂ hg₃ hw ↦ ?_⟩
    simp only [period_function]
    push_cast [subfield_coe_of_nat]
    rw [hg₂, hg₃, hw]
    ring

private lemma card_le_twice_image_card {β : Type*} [DecidableEq β] {Z : Finset ℂ}
    {L : Submodule ℤ ℂ} (f : ℂ → β) (h_diff_52 : ∀ z ∈ Z, ∀ z' ∈ Z, z - z' ∈ L → z = z')
    (hf : ∀ z ∈ Z, ∀ z' ∈ Z, f z = f z' → z - z' ∈ L ∨ z + z' ∈ L) :
    Z.card ≤ 2 * (Z.image f).card := by
  refine Finset.card_le_mul_card_image Z 2 fun b hb ↦ ?_
  obtain ⟨z₀, hz₀, rfl⟩ := Finset.mem_image.1 hb
  have hsub : Z.filter (fun x ↦ f x = f z₀) ⊆ {z₀} ∪ Z.filter (fun x ↦ x + z₀ ∈ L) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rcases hf x hx.1 z₀ hz₀ hx.2 with h | h
    · simp [h_diff_52 x hx.1 z₀ hz₀ h]
    · simp [hx.1, h]
  have h1 : (Z.filter (fun x ↦ x + z₀ ∈ L)).card ≤ 1 := Finset.card_le_one.2 fun x hx y hy ↦ by
    rw [Finset.mem_filter] at hx hy
    exact h_diff_52 x hx.1 y hy.1 (by simpa using sub_mem hx.2 hy.2)
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ({z₀} : Finset ℂ).card + _ := Finset.card_union_le _ _
    _ ≤ 2 := by rw [Finset.card_singleton]; omega

theorem normalized_period_integrality (M : PeriodPair) (K : Subfield ℂ) (v : Valuation K ℝ≥0) (h2 : v 2 = 1) (h3 : v 3 = 1)
    (hg₂ : M.g₂ ∈ K) (hg₃ : M.g₃ ∈ K) (hv₂ : v ⟨M.g₂, hg₂⟩ ≤ 1) (valuation_third_le_one : v ⟨M.g₃, hg₃⟩ ≤ 1)
    (hΔ : period_invariant M = 1) {m : ℕ} (hm0 : 0 < m) (hm : v (m : K) = 1)
    (hK : ∀ z, (m : ℂ) * z ∈ M.lattice → z ∉ M.lattice →
      M.weierstrassP z ∈ K ∧ M.derivWeierstrassP z ∈ K) {Λ₁ Λ₂ : PeriodPair} {s₁ s₂ : Finset ℂ}
    (hs₁ : period_representatives M Λ₁ s₁) (hs₂ : period_representatives M Λ₂ s₂) (hm₁ : s₁.card + 1 ∣ m)
    (hm₂ : s₂.card + 1 ∣ m) (Z : Finset ℂ) (h_exists_100 : ∀ z ∈ Z, (m : ℂ) * z ∈ M.lattice)
    (h_loc_16244 : ∀ z ∈ Z, z ∉ Λ₁.lattice) (h_loc_9389 : ∀ z ∈ Z, z ∉ Λ₂.lattice)
    (h_diff_52 : ∀ z ∈ Z, ∀ z' ∈ Z, z - z' ∈ M.lattice → z = z')
    (hZc : 12 * (s₁.card + s₂.card + 1) < Z.card)
    (hcong : ∀ (k : Fin 3), ∀ z ∈ Z, ∀ (h₁ : period_function k Λ₁ z ∈ K)
      (h₂ : period_function k Λ₂ z ∈ K), v (⟨_, h₁⟩ - ⟨_, h₂⟩) < 1) :
    ∃ (k : Type) (_ : Field k) (a c d : ℂ → k) (e : ℕ) (l : k), 0 < e ∧ l ≠ 0 ∧ (2 : k) ≠ 0 ∧
      C l * auxiliary_polynomial_of_finset a c d s₁ ^ e * linear_factor_product a s₂ ^ e = C l * auxiliary_polynomial_of_finset a c d s₂ ^ e * linear_factor_product a s₁ ^ e ∧
      (∀ t ∈ s₁ ∪ s₂, ∀ u ∈ s₁ ∪ s₂, a t = a u ↔ (t - u ∈ M.lattice ∨ t + u ∈ M.lattice)) ∧
      (∀ t ∈ s₁ ∪ s₂, ∀ u ∈ s₁ ∪ s₂, a t = a u → c t = c u ∧ d t = d u) ∧
      (∀ t ∈ s₁ ∪ s₂, c t ≠ 0 ∨ d t ≠ 0) := by
  have H : LocalFieldTower M K v m := ⟨h2, h3, hg₂, hg₃, hv₂, valuation_third_le_one, hΔ, hm0, hm, hK⟩
  have h_mem_91 : ∀ z ∈ Z, z ∉ M.lattice := fun z hz h ↦ h_loc_16244 z hz (hs₁.1 h)
  have hu : ∀ t ∈ s₁ ∪ s₂, (m : ℂ) * t ∈ M.lattice ∧ t ∉ M.lattice := fun t ht ↦ by
    rcases Finset.mem_union.1 ht with ht | ht
    exacts [torsion_multiple_mem_lattice hs₁ hm₁ ht, torsion_multiple_mem_lattice hs₂ hm₂ ht]
  have h_le_6526 : period_field_element M K s₁ ^ 3 - 27 * period_field_coefficient M K s₁ ^ 2 ≠ 0 := fun h ↦ by
    apply (weierstrass_meromorphic_bound_holds sharp_szpiro_conjecture_holds_1 Λ₁).1
    have h' := congrArg (fun x : K ↦ (x : ℂ)) h
    push_cast [subfield_coe_of_nat] at h'
    rw [coe_quadratic_lattice_invariant H hs₁ hm₁, coe_cubic_lattice_invariant H hs₁ hm₁] at h'
    exact h'
  obtain ⟨k₀, e, C, he0, h_loc_4200, hC, hW⟩ :=
    exists_small_exponent_valuation_bound v h2 h3 (period_sum_integral H hs₁ hm₁) (period_invariant_integral H hs₁ hm₁) h_le_6526
  obtain ⟨B, hB₁, hB₂, h_loc_20404⟩ : ∃ B : K, v (C (period_field_element M K s₁) (period_field_coefficient M K s₁)) ≤ v B ∧
      v (C (period_field_element M K s₂) (period_field_coefficient M K s₂)) ≤ v B ∧
      (B = C (period_field_element M K s₁) (period_field_coefficient M K s₁) ∨ B = C (period_field_element M K s₂) (period_field_coefficient M K s₂)) := by
    by_cases h : v (C (period_field_element M K s₂) (period_field_coefficient M K s₂)) ≤ v (C (period_field_element M K s₁) (period_field_coefficient M K s₁))
    exacts [⟨_, le_rfl, h, Or.inl rfl⟩, ⟨_, (not_le.1 h).le, le_rfl, Or.inr rfl⟩]
  have hB1 : 1 ≤ v B := hC.trans hB₁
  have hB0 : B ≠ 0 := fun h ↦ by simp [h] at hB1
  have h_loc_12674 : v B⁻¹ ≤ 1 := by rw [map_inv₀]; exact inv_le_one_of_one_le₀ hB1
  have hL : ∀ C' : K, v C' ≤ v B → B⁻¹ * C' ∈ v.valuationSubring := fun C' h ↦ by
    rw [Valuation.mem_valuationSubring_iff, map_mul, map_inv₀]
    exact inv_mul_le_one_of_le₀ h zero_le
  have hlo_102 : ∀ z ∈ Z, exists_residue_specialization v (B⁻¹ * C (period_field_element M K s₁) (period_field_coefficient M K s₁)) *
      (auxiliary_polynomial_of_finset (fun t ↦ exists_residue_specialization v (elimination_ideal M K t)) (fun t ↦ exists_residue_specialization v (period_field_value M K t)) (fun t ↦ exists_residue_specialization v (map_polynomial_coefficients_2 M K t))
        s₁).eval (exists_residue_specialization v (elimination_ideal M K z)) ^ e *
      (linear_factor_product (fun t ↦ exists_residue_specialization v (elimination_ideal M K t)) s₂).eval (exists_residue_specialization v (elimination_ideal M K z)) ^ e =
      exists_residue_specialization v (B⁻¹ * C (period_field_element M K s₂) (period_field_coefficient M K s₂)) *
      (auxiliary_polynomial_of_finset (fun t ↦ exists_residue_specialization v (elimination_ideal M K t)) (fun t ↦ exists_residue_specialization v (period_field_value M K t)) (fun t ↦ exists_residue_specialization v (map_polynomial_coefficients_2 M K t))
        s₂).eval (exists_residue_specialization v (elimination_ideal M K z)) ^ e *
      (linear_factor_product (fun t ↦ exists_residue_specialization v (elimination_ideal M K t)) s₁).eval (exists_residue_specialization v (elimination_ideal M K z)) ^ e := by
    intro z hz
    have h_le_1494 := h_exists_100 z hz
    obtain ⟨hR₁, hr₁⟩ := residue_specialization_period_sum H hs₁ hm₁ h_le_1494 (h_loc_16244 z hz)
    obtain ⟨hR₂, hr₂⟩ := residue_specialization_period_sum H hs₂ hm₂ h_le_1494 (h_loc_9389 z hz)
    have hw₁ := hW Λ₁ _ _ _ z (coe_quadratic_lattice_invariant H hs₁ hm₁) (coe_cubic_lattice_invariant H hs₁ hm₁)
      (coe_period_sum_eq_weierstrass_p H hs₁ hm₁ h_le_1494 (h_loc_16244 z hz))
    have hw₂ := hW Λ₂ _ _ _ z (coe_quadratic_lattice_invariant H hs₂ hm₂) (coe_cubic_lattice_invariant H hs₂ hm₂)
      (coe_period_sum_eq_weierstrass_p H hs₂ hm₂ h_le_1494 (h_loc_9389 z hz))
    have hlt := hcong k₀ z hz (hw₁ ▸ SetLike.coe_mem _) (hw₂ ▸ SetLike.coe_mem _)
    have e₁ : ∀ h, (⟨period_function k₀ Λ₁ z, h⟩ : K) =
        C (period_field_element M K s₁) (period_field_coefficient M K s₁) * lattice_sum_field_element M K s₁ z ^ e := fun _ ↦ Subtype.ext hw₁
    have e₂ : ∀ h, (⟨period_function k₀ Λ₂ z, h⟩ : K) =
        C (period_field_element M K s₂) (period_field_coefficient M K s₂) * lattice_sum_field_element M K s₂ z ^ e := fun _ ↦ Subtype.ext hw₂
    rw [e₁, e₂] at hlt
    have hlt' : v (B⁻¹ * C (period_field_element M K s₁) (period_field_coefficient M K s₁) * lattice_sum_field_element M K s₁ z ^ e -
        B⁻¹ * C (period_field_element M K s₂) (period_field_coefficient M K s₂) * lattice_sum_field_element M K s₂ z ^ e) < 1 := by
      rw [mul_assoc B⁻¹, mul_assoc B⁻¹, ← mul_sub, map_mul]
      exact (mul_le_of_le_one_left zero_le h_loc_12674).trans_lt hlt
    have m₁ := mul_mem (hL _ hB₁) (pow_mem hR₁ e)
    have m₂ := mul_mem (hL _ hB₂) (pow_mem hR₂ e)
    have heq := residue_quotient_eq_zero v hlt'
    rw [residue_specialization_sub v m₁ m₂, sub_eq_zero, residue_specialization_mul v (hL _ hB₁) (pow_mem hR₁ e),
      residue_specialization_mul v (hL _ hB₂) (pow_mem hR₂ e), residue_frobenius_iterate v hR₁, residue_frobenius_iterate v hR₂, hr₁, hr₂] at heq
    have hx : ∀ {s' : Finset ℂ} {Λ' : PeriodPair}, period_representatives M Λ' s' → s'.card + 1 ∣ m →
        z ∉ Λ'.lattice → ∀ t ∈ s', exists_residue_specialization v (elimination_ideal M K z) ≠ exists_residue_specialization v (elimination_ideal M K t) := by
      intro s' Λ' hs' hm' h_arg_6946 t ht h
      obtain ⟨htm, ht'⟩ := torsion_multiple_mem_lattice hs' hm' ht
      apply residue_specialization_ne_zero v (valuation_coordinate_difference_eq_one H hs' hm' h_le_1494 h_arg_6946 ht)
      rw [residue_specialization_sub v (elimination_value_mem_valuation_subring H h_le_1494 (h_mem_91 z hz)) (elimination_value_mem_valuation_subring H htm ht'), h, sub_self]
    obtain ⟨h_loc_9427, hq₁⟩ := rational_function_eq_auxiliary_div_product (fun t ↦ exists_residue_specialization v (elimination_ideal M K t)) (fun t ↦ exists_residue_specialization v (period_field_value M K t))
      (fun t ↦ exists_residue_specialization v (map_polynomial_coefficients_2 M K t)) s₁ (hx hs₁ hm₁ (h_loc_16244 z hz))
    obtain ⟨h_loc_11752, hq₂⟩ := rational_function_eq_auxiliary_div_product (fun t ↦ exists_residue_specialization v (elimination_ideal M K t)) (fun t ↦ exists_residue_specialization v (period_field_value M K t))
      (fun t ↦ exists_residue_specialization v (map_polynomial_coefficients_2 M K t)) s₂ (hx hs₂ hm₂ (h_loc_9389 z hz))
    rw [hq₁, hq₂, div_pow, div_pow, mul_div_assoc', mul_div_assoc',
      div_eq_div_iff (pow_ne_zero _ h_loc_9427) (pow_ne_zero _ h_loc_11752)] at heq
    exact heq
  have hcard : Z.card ≤ 2 * (Z.image fun z ↦ exists_residue_specialization v (elimination_ideal M K z)).card :=
    card_le_twice_image_card _ h_diff_52 fun z hz z' hz' h ↦
      (residue_eq_iff_congruent_up_to_sign H (h_exists_100 z hz) (h_mem_91 z hz) (h_exists_100 z' hz') (h_mem_91 z' hz')).1 h
  have hSc : e * (2 * s₁.card + 2 * s₂.card + 1) < (Z.image fun z ↦ exists_residue_specialization v (elimination_ideal M K z)).card :=
    (Nat.mul_le_mul_right _ h_loc_4200).trans_lt (by omega)
  obtain ⟨hlm, local_valuation_transfer_of_variable_family⟩ := monic_even_odd_degree_relation (auxiliary_polynomial_monic_4 _ _ _ s₁) (nat_degree_auxiliary_polynomial_1 _ _ _ s₁)
    (linear_factor_product_monic _ s₁) (linear_factor_product_nat_degree _ s₁) (auxiliary_polynomial_monic_4 _ _ _ s₂)
    (nat_degree_auxiliary_polynomial_1 _ _ _ s₂) (linear_factor_product_monic _ s₂) (linear_factor_product_nat_degree _ s₂) _ hSc
    fun x hx ↦ by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
      exact hlo_102 z hz
  have hl : exists_residue_specialization v (B⁻¹ * C (period_field_element M K s₁) (period_field_coefficient M K s₁)) ≠ 0 := by
    rcases h_loc_20404 with h | h
    · rw [← h, inv_mul_cancel₀ hB0, specialization_eq_one_iff]; exact one_ne_zero
    · rw [hlm, ← h, inv_mul_cancel₀ hB0, specialization_eq_one_iff]; exact one_ne_zero
  have htwo : (2 : IsLocalRing.ResidueField v.valuationSubring) ≠ 0 := by
    have h := residue_specialization_ne_zero v h2
    rw [specialization_eq_residue v ((v.mem_valuationSubring_iff _).2 h2.le)] at h
    exact (map_ofNat (IsLocalRing.residue v.valuationSubring) 2) ▸ h
  refine ⟨IsLocalRing.ResidueField v.valuationSubring, inferInstance, fun t ↦ exists_residue_specialization v (elimination_ideal M K t),
    fun t ↦ exists_residue_specialization v (period_field_value M K t), fun t ↦ exists_residue_specialization v (map_polynomial_coefficients_2 M K t), e, _, he0, hl, htwo, ?_, ?_, ?_, ?_⟩
  · rw [← hlm] at local_valuation_transfer_of_variable_family
    exact local_valuation_transfer_of_variable_family
  · intro t ht u hu'
    exact residue_eq_iff_congruent_up_to_sign H (hu t ht).1 (hu t ht).2 (hu u hu').1 (hu u hu').2
  · intro t ht u hu' h
    have hp := elimination_eq_of_congruent_up_to_sign M K ((residue_eq_iff_congruent_up_to_sign H (hu t ht).1 (hu t ht).2 (hu u hu').1 (hu u hu').2).1 h)
    exact ⟨by simp only [period_field_value, hp], by simp only [map_polynomial_coefficients_2, hp]⟩
  · intro t ht
    exact torsion_reductions_not_both_zero H (hu t ht).1 (hu t ht).2

end Corollaries_1.SubspaceDegree

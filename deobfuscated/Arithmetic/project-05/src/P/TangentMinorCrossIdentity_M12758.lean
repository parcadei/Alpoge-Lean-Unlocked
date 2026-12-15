module
public import P.GrowthDualityHypotheses_M48503
public import P.FinitePlaceSumLe_M83490
public import P.FgAdjoinAndIsTranscendenceBasis_M56140
public import P.ExistsAnalyticInverseAdd_M16151

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open NumberField MvPolynomial w_arith.V.EffectiveForm_1

namespace polynomial_growth_condition_4

section Bounds
variable {G G' : ℕ → ℕ}

theorem lt_prime_power_window (hG : Num_100 G) (b : ℕ) : b < G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 b
  omega

theorem maj_100 (hG : Num_100 G) (b : ℕ) {i j : ℕ} (hij : i ≤ j) : G^[i] b ≤ G^[j] b := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (lt_prime_power_window hG _).le

theorem add_le_iterate_succ_of_le_iterate_2 (hG : Num_100 G) (b n : ℕ) : b + n ≤ G^[n] b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have := lt_prime_power_window hG (G^[n] b)
    omega

theorem two_pow_succ_le_of_scale_separation (hG : Num_100 G) (b : ℕ) : 2 ^ b ≤ G b :=
  calc 2 ^ b ≤ (b + 2) ^ b := Nat.pow_le_pow_left (by omega) _
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

theorem factorial_mul_exp_pow_le (hG : Num_100 G) (b : ℕ) : b.factorial ≤ G b :=
  calc b.factorial ≤ b ^ b := Nat.factorial_le_pow b
    _ ≤ (b + 2) ^ b := Nat.pow_le_pow_left (by omega) _
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

theorem iterate_le_majorant (blo_104 : theta_locus_at 1 G G') (g : ℕ) {n : ℕ} (hn : n ≤ 99) : G^[n] g ≤ G' g := by
  have h2 : G^[n] g ≤ G^[G^[99] g] g :=
    maj_100 blo_104.1 g (by have := add_le_iterate_succ_of_le_iterate_2 blo_104.1 g 99; omega)
  have h3 : jump_1 G g ≤ G' g := by simpa using blo_104.2 g
  exact h2.trans h3

def auxiliary_substitution_3 (G : ℕ → ℕ) (g : ℕ) : ℕ := (2 ^ G^[5] g).factorial

theorem auxiliary_substitution_le_of_theta_locus (blo_104 : theta_locus_at 1 G G') (g : ℕ) : auxiliary_substitution_3 G g ≤ G' g := by
  have hG := blo_104.1
  calc auxiliary_substitution_3 G g ≤ G (2 ^ G^[5] g) := factorial_mul_exp_pow_le hG _
    _ ≤ G (G (G^[5] g)) := hG.1 (two_pow_succ_le_of_scale_separation hG _)
    _ = G^[7] g := by simp only [Function.iterate_succ_apply']
    _ ≤ G' g := iterate_le_majorant blo_104 g (by norm_num)

end Bounds

section local_dedekind_condition
variable {α K L : Type} [Field K] [Field L]

lemma exists_clear_inverse_monomials (S : Finset α) (q : MvPolynomial (α ⊕ α) ℤ) :
    ∃ (n : ℕ) (q' : MvPolynomial α ℤ), ∀ (M : Type) [Field M] (v : α → M),
      (∀ i, i ∈ S ↔ v i ≠ 0) →
        aeval (Sum.elim v fun i => (v i)⁻¹) q * (∏ i ∈ S, v i) ^ n = aeval v q' := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, fun M _ v _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨n₁, p', hp'⟩ := hp
    obtain ⟨n₂, q', hq'⟩ := hq
    refine ⟨n₁ + n₂, p' * (∏ i ∈ S, X i) ^ n₂ + q' * (∏ i ∈ S, X i) ^ n₁, fun M _ v wed_100 => ?_⟩
    simp only [map_add, map_mul, map_pow, map_prod, aeval_X, ← hp' M v wed_100, ← hq' M v wed_100]
    ring
  | mul_X p a hp =>
    obtain ⟨n, p', hp'⟩ := hp
    cases a with
    | inl i =>
      exact ⟨n, p' * X i, fun M _ v wed_100 => by
        simp only [map_mul, aeval_X, Sum.elim_inl, ← hp' M v wed_100]; ring⟩
    | inr i =>
      by_cases hi : i ∈ S
      · refine ⟨n + 1, p' * ∏ j ∈ S.erase i, X j, fun M _ v wed_100 => ?_⟩
        have h0 : v i ≠ 0 := (wed_100 i).1 hi
        simp only [map_mul, map_prod, aeval_X, Sum.elim_inr, ← hp' M v wed_100, ← Finset.mul_prod_erase S v hi]
        field_simp
        ring
      · refine ⟨0, 0, fun M _ v wed_100 => ?_⟩
        have h0 : v i = 0 := by
          by_contra h
          exact hi ((wed_100 i).2 h)
        simp [h0]

def doubled_coordinates_1 (v : α → L) : α ⊕ α → L := Sum.elim v fun a => (v a)⁻¹

lemma specializes_of_same_support [Finite α] {ξ : α → K} {x : α → L} (h : Specialises_1 ξ x)
    (hx : ∀ i, ξ i ≠ 0 ↔ x i ≠ 0) : Specialises_1 (doubled_coordinates_1 ξ) (doubled_coordinates_1 x) := by
  classical
  have := Fintype.ofFinite α
  intro q hq
  obtain ⟨n, q', hq'⟩ := exists_clear_inverse_monomials (Finset.univ.filter fun i => ξ i ≠ 0) q
  have h1 := hq' K ξ fun i => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have h2 := hq' L x fun i => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hx i
  rw [doubled_coordinates_1] at hq
  rw [hq, zero_mul] at h1
  have h3 := h q' h1.symm
  rw [← h2] at h3
  rw [doubled_coordinates_1]
  refine (mul_eq_zero.mp h3).resolve_right (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i hi => ?_))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact (hx i).1 hi

end local_dedekind_condition

variable {r N : ℕ}

abbrev SmoothCoordinateFrame (r N : ℕ) := Option (Fin N) × Fin (r + 1)

abbrev relation_family (r N : ℕ) := Option (Fin (r + 1) ⊕ (Fin N × Fin (r + 1)))

def tangent_minor_cross_identity (a b : SmoothCoordinateFrame r N) : MvPolynomial (SmoothCoordinateFrame r N ⊕ SmoothCoordinateFrame r N) ℤ := X (.inl a) * X (.inr b)

@[simp] lemma valuation_ratio {M : Type} [Field M] (v : SmoothCoordinateFrame r N → M) (a b : SmoothCoordinateFrame r N) :
    aeval (doubled_coordinates_1 v) (tangent_minor_cross_identity a b) = v a * (v b)⁻¹ := by
  simp [tangent_minor_cross_identity, doubled_coordinates_1]

def exists_small_separating_set {K : Type} [Field K] (Λ : Fin (r + 1) → Finset (Fin (r + 1))) (ξ : SmoothCoordinateFrame r N → K) :
    Set (Fin N × Fin (r + 1)) :=
  {k | Λ k.2 = ∅ ∧ ξ (some k.1, k.2) ≠ 0}

open Classical in
def tangent_minor_polynomial (S : Set (Fin N × Fin (r + 1))) (o : Fin (r + 1)) (ch : Fin N × Fin (r + 1) → Fin (r + 1))
    (i : Fin N × Fin (r + 1)) : relation_family r N → MvPolynomial (SmoothCoordinateFrame r N ⊕ SmoothCoordinateFrame r N) ℤ
  | none => tangent_minor_cross_identity (some i.1, i.2) (some i.1, ch i)
  | some (.inl l) => tangent_minor_cross_identity (none, l) (none, o)
  | some (.inr k) =>
    if k ∈ S then tangent_minor_cross_identity (some k.1, k.2) (some k.1, ch k) * tangent_minor_cross_identity (some i.1, ch i) (some i.1, i.2) else 1

theorem exists_integral_coordinate {K : Type} [Field K] [CharZero K] (Λ : Fin (r + 1) → Finset (Fin (r + 1)))
    (ξ : SmoothCoordinateFrame r N → K)
    (H : ∀ O : ValuationSubring K, (∀ c : ℚ, (c : K) ∈ O) → IntegralAt_1 Λ O (fun l => ξ (none, l)) →
      ∃ j, IntegralAt_1 Λ O fun l => ξ (some j, l))
    {o : Fin (r + 1)} {ch : Fin N × Fin (r + 1) → Fin (r + 1)} {i : Fin N × Fin (r + 1)} (ho : Λ o = ∅)
    (h_loc_23709 : ξ (none, o) ≠ 0) (hi : i ∈ exists_small_separating_set Λ ξ) (hch : ∀ k ∈ exists_small_separating_set Λ ξ, ξ (some k.1, ch k) ≠ 0) :
    (aeval (doubled_coordinates_1 ξ) (tangent_minor_polynomial (exists_small_separating_set Λ ξ) o ch i none))⁻¹ ∈
      Algebra.adjoin ℚ (Set.range fun b => aeval (doubled_coordinates_1 ξ) (tangent_minor_polynomial (exists_small_separating_set Λ ξ) o ch i b)) := by
  classical
  set S := exists_small_separating_set Λ ξ
  set z : relation_family r N → K := fun b => aeval (doubled_coordinates_1 ξ) (tangent_minor_polynomial S o ch i b)
  set A := Algebra.adjoin ℚ (Set.range z)
  have h_analytic_18 : ∀ b, z b ∈ A := fun b => Algebra.subset_adjoin ⟨b, rfl⟩
  have hu : z none = ξ (some i.1, i.2) * (ξ (some i.1, ch i))⁻¹ := by simp [z, tangent_minor_polynomial]
  have mul_vec_mem_kernel : ξ (some i.1, i.2) ≠ 0 := hi.2
  have hc0 : ξ (some i.1, ch i) ≠ 0 := hch i hi
  have hu0 : z none ≠ 0 := by rw [hu]; exact mul_ne_zero mul_vec_mem_kernel (inv_ne_zero hc0)
  by_contra hnot
  let f : A.toSubring := ⟨z none, h_analytic_18 none⟩
  have hI : Ideal.span {f} ≠ ⊤ := by
    intro htop
    obtain ⟨v, wed_100⟩ := (Ideal.span_singleton_eq_top.mp htop).exists_right_inv
    apply hnot
    have h1 : z none * (v : K) = 1 := congrArg Subtype.val wed_100
    rw [inv_eq_of_mul_eq_one_right h1]
    exact v.2
  obtain ⟨V, h_loc_752, hV⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  have hQ : ∀ c : ℚ, (c : K) ∈ V := fun c => by
    have := h_loc_752 (Subalgebra.algebraMap_mem A c)
    simpa using this
  have hint : IntegralAt_1 Λ V (fun l => ξ (none, l)) := by
    refine ⟨o, ho, h_loc_23709, fun l => ?_⟩
    have := h_loc_752 (h_analytic_18 (some (.inl l)))
    simpa [z, tangent_minor_polynomial, div_eq_mul_inv] using this
  obtain ⟨j, o', ho', eva_108, szp_100⟩ := H V hQ hint
  have hk : (j, o') ∈ S := ⟨ho', eva_108⟩
  have h_loc_24255 : ξ (some j, ch (j, o')) ≠ 0 := hch _ hk
  have h1 : z (some (.inr (j, o'))) ∈ V := h_loc_752 (h_analytic_18 _)
  have h2 : ξ (some j, ch (j, o')) / ξ (some j, o') ∈ V := szp_100 _
  have h3 : (z none)⁻¹ ∈ V := by
    have e : (z none)⁻¹ = z (some (.inr (j, o'))) * (ξ (some j, ch (j, o')) / ξ (some j, o')) := by
      rw [hu]
      simp only [z, tangent_minor_polynomial, if_pos hk, map_mul, valuation_ratio]
      field_simp
    rw [e]
    exact mul_mem h1 h2
  have hlt : V.valuation (z none) < 1 := (V.mem_nonunits_iff).1 (hV ⟨f, Ideal.subset_span rfl, rfl⟩)
  have hle := (V.valuation_le_one_iff _).mpr h3
  have h5 := congrArg V.valuation (mul_inv_cancel₀ hu0)
  rw [map_mul, map_one] at h5
  exact lt_irrefl _ (h5 ▸ (mul_le_of_le_one_right' hle).trans_lt hlt)

theorem exists_integer_of_rational_size {G : ℕ → ℕ} (h_loc_23921 : Pol_100.EquivariantRadialContraction G) {E : FinitelyIndexedField} {g : ℕ} (hτ : Fintype.card E.τ ≤ g)
    (hy : ∀ l, Alg_102 g E.y (E.y l)) {q : E.K} (hq : q ∈ (⊥ : IntermediateField ℚ E.K))
    (hs : Alg_102 g E.y q) : ∃ n : ℤ, (((2 ^ G g).factorial : ℕ) : E.K) * q = n := by
  classical
  obtain ⟨a, b, -, hb, analytic_polynomial_condition_of_special_linear, hab⟩ := h_loc_23921.2.2.2.2.1 E g E.τ E.y q ⟨hτ, hτ, hy⟩ hs ((bot_le : (⊥ : IntermediateField ℚ E.K) ≤ gen E.y) hq)
  obtain ⟨q₀, rfl⟩ := IntermediateField.mem_bot.mp hq
  have exists_mvpolynomial_of_bivariate : C q₀ * map (algebraMap ℤ ℚ) b - map (algebraMap ℤ ℚ) a = 0 := by
    apply E.indep
    simp only [map_sub, map_mul, aeval_C, aeval_map_algebraMap, map_zero]
    rw [mul_comm, hab, sub_self]
  have hb' : b ≠ 0 := fun h => analytic_polynomial_condition_of_special_linear (by simp [h])
  obtain ⟨β, hβ⟩ := (MvPolynomial.ne_zero_iff).mp hb'
  have hcoeff : (b.coeff β : ℚ) * q₀ = a.coeff β := by
    have := MvPolynomial.eq_zero_iff.mp exists_mvpolynomial_of_bivariate β
    simp only [coeff_sub, coeff_C_mul, coeff_map, algebraMap_int_eq, eq_intCast] at this
    linear_combination this
  have hle : (b.coeff β).natAbs ≤ 2 ^ G g :=
    (Finset.single_le_sum (f := fun a => (b.coeff a).natAbs) (fun _ _ => Nat.zero_le _)
      (mem_support_iff.mpr hβ)).trans hb.2
  have hdvd : (b.coeff β).natAbs ∣ (2 ^ G g).factorial :=
    Nat.dvd_factorial (Int.natAbs_pos.mpr hβ) hle
  obtain ⟨e, he⟩ := Int.natAbs_dvd.mp (Int.natCast_dvd_natCast.mpr hdvd)
  refine ⟨e * a.coeff β, ?_⟩
  have lie_bracket_eq_zero_of_ne : (((2 ^ G g).factorial : ℕ) : E.K) = ((b.coeff β * e : ℤ) : E.K) := by exact_mod_cast he
  rw [lie_bracket_eq_zero_of_ne]
  have hc : ((b.coeff β : ℤ) : E.K) * ((q₀ : ℚ) : E.K) = ((a.coeff β : ℤ) : E.K) := by
    have := congrArg (algebraMap ℚ E.K) hcoeff
    simpa using this
  simp only [Int.cast_mul, eq_ratCast] at hc ⊢
  calc (b.coeff β : E.K) * e * q₀ = e * ((b.coeff β : E.K) * q₀) := by ring
    _ = e * a.coeff β := by rw [hc]

theorem exists_int_mv_polynomial_aeval_eq_mul {ι K : Type} [Field K] [CharZero K] {L : IntermediateField ℚ K} (p : MvPolynomial ι L)
    (D : ℕ) (hp : ∀ a, ∃ n : ℤ, (D : K) * (p.coeff a : K) = n) :
    ∃ p' : MvPolynomial ι ℤ, ∀ z : ι → K, aeval z p' = D * aeval z p := by
  classical
  choose n hn using hp
  refine ⟨∑ a ∈ p.support, monomial a (n a), fun z => ?_⟩
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, aeval_monomial, Finset.mul_sum, algebraMap_int_eq, eq_intCast, ← hn]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [IntermediateField.algebraMap_apply]
  ring

variable {G : ℕ → ℕ}

theorem alg_of_size_frame_ratio (hA : Pol_100.integral_subfield_condition_1 G) (hG : Num_100 G) {E : FinitelyIndexedField} {g : ℕ} {ξ : SmoothCoordinateFrame r N → E.K}
    (hF : ∀ v, Alg_102 g E.y (ξ v)) (a b : SmoothCoordinateFrame r N) : Alg_102 (G (G g)) E.y (ξ a * (ξ b)⁻¹) :=
  (hA E (G g) _ _ ((hF a).mono (lt_prime_power_window hG g).le) (Pol_100.integral_subfield_condition_1.exi_104 hA (hF b))).2.1

theorem coordinate_choice_specialization (hA : Pol_100.integral_subfield_condition_1 G) (hG : Num_100 G) {E : FinitelyIndexedField} {g : ℕ} {ξ : SmoothCoordinateFrame r N → E.K}
    (hF : ∀ v, Alg_102 g E.y (ξ v)) (S : Set (Fin N × Fin (r + 1))) (o : Fin (r + 1))
    (ch : Fin N × Fin (r + 1) → Fin (r + 1)) (i : Fin N × Fin (r + 1)) (b : relation_family r N) :
    Alg_102 (G (G (G g))) E.y (aeval (doubled_coordinates_1 ξ) (tangent_minor_polynomial S o ch i b)) := by
  classical
  rcases b with _ | (l | k)
  · simpa [tangent_minor_polynomial] using (alg_of_size_frame_ratio hA hG hF _ _).mono (lt_prime_power_window hG _).le
  · simpa [tangent_minor_polynomial] using (alg_of_size_frame_ratio hA hG hF _ _).mono (lt_prime_power_window hG _).le
  · by_cases hk : k ∈ S
    · simpa [tangent_minor_polynomial, hk] using (hA E _ _ _ (alg_of_size_frame_ratio hA hG hF (some k.1, k.2) (some k.1, ch k))
        (alg_of_size_frame_ratio hA hG hF (some i.1, ch i) (some i.1, i.2))).2.1
    · have h1 := Pol_100.integral_subfield_condition_1.power_series_condition_map hA (hF (none, 0)) 1 (by simp [Nat.one_le_two_pow])
      have h2 : Alg_102 (G (G (G g))) E.y ((1 : ℤ) : E.K) :=
        h1.mono ((lt_prime_power_window hG _).le.trans (lt_prime_power_window hG _).le)
      simpa [tangent_minor_polynomial, hk] using h2

theorem exists_integral_polynomial_relation (h_loc_23921 : Pol_100.EquivariantRadialContraction G) (hG : Num_100 G) {E : FinitelyIndexedField} {g : ℕ}
    {ξ : SmoothCoordinateFrame r N → E.K} (hF : E.Inv_100 g ξ) (S : Set (Fin N × Fin (r + 1))) (o : Fin (r + 1))
    (ch : Fin N × Fin (r + 1) → Fin (r + 1)) (i : Fin N × Fin (r + 1))
    (hu0 : aeval (doubled_coordinates_1 ξ) (tangent_minor_polynomial S o ch i none) ≠ 0)
    (hmem : (aeval (doubled_coordinates_1 ξ) (tangent_minor_polynomial S o ch i none))⁻¹ ∈
      Algebra.adjoin ℚ (Set.range fun b => aeval (doubled_coordinates_1 ξ) (tangent_minor_polynomial S o ch i b))) :
    ∃ P : MvPolynomial (relation_family r N) ℤ, (auxiliary_substitution_3 G g : E.K) =
      aeval (doubled_coordinates_1 ξ) (tangent_minor_polynomial S o ch i none) *
        aeval (fun b => aeval (doubled_coordinates_1 ξ) (tangent_minor_polynomial S o ch i b)) P := by
  classical
  set z : relation_family r N → E.K := fun b => aeval (doubled_coordinates_1 ξ) (tangent_minor_polynomial S o ch i b)
  set u := z none
  have hA := h_loc_23921.alg_size_arithmetic
  set g₁ := G (G (G g))
  have hgg : g < G g := lt_prime_power_window hG g
  have hg₁ : G g ≤ g₁ := (lt_prime_power_window hG _).le.trans (lt_prime_power_window hG _).le
  have hsize : ∀ b, Alg_102 g₁ E.y (z b) := coordinate_choice_specialization hA hG hF.2.2 S o ch i
  have hρ : Alg_102 g₁ E.y u⁻¹ := by
    have := (alg_of_size_frame_ratio hA hG hF.2.2 (some i.1, ch i) (some i.1, i.2)).mono (lt_prime_power_window hG (G (G g))).le
    convert this using 1
    simp [u, z, tangent_minor_polynomial]
  let c : Empty → E.K := fun e => e.elim
  have hc : E.Inv_100 g₁ c := ⟨hF.1.trans (hgg.le.trans hg₁), by simp, fun e => e.elim⟩
  have hcard : Fintype.card (relation_family r N) ≤ g₁ := by
    have h1 : Fintype.card (relation_family r N) = Fintype.card (SmoothCoordinateFrame r N) + 1 := by
      simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
    have := hF.2.1
    omega
  have h_loc_4881 : E.Inv_100 g₁ z := ⟨hF.1.trans (hgg.le.trans hg₁), hcard, hsize⟩
  have hint : IsIntegral (Algebra.adjoin (gen c) (Set.range z)) u⁻¹ := by
    have hle : Algebra.adjoin ℚ (Set.range z) ≤
        (Algebra.adjoin (gen c) (Set.range z)).restrictScalars ℚ :=
      Algebra.adjoin_le Algebra.subset_adjoin
    have h2 := isIntegral_algebraMap (R := Algebra.adjoin (gen c) (Set.range z)) (A := E.K)
      (x := ⟨u⁻¹, hle hmem⟩)
    exact h2
  obtain ⟨W, h_monic_17, -, h_cont_42, hW⟩ := h_loc_23921.finite_monomial_family_bound E g₁ Empty (relation_family r N) c z u⁻¹ hc h_loc_4881 hρ hint
  have hbot : gen c = ⊥ := by rw [gen, Set.range_eq_empty, IntermediateField.adjoin_empty]
  have hy : ∀ l, Alg_102 (G g₁) E.y (E.y l) := fun l =>
    ((hA E g (ξ (none, 0)) (ξ (none, 0)) (hF.2.2 _) (hF.2.2 _)).2.2.2.2.1 l).mono (hG.1 (hgg.le.trans hg₁))
  have hτ : Fintype.card E.τ ≤ G g₁ := hF.1.trans (hgg.le.trans (hg₁.trans (lt_prime_power_window hG _).le))
  have nonvanishing_on_closed_ball_of_frequently : ∀ k a, ∃ n : ℤ, (auxiliary_substitution_3 G g : E.K) * ((W.coeff k).coeff a : E.K) = n := by
    intro k a
    have h_loc_11548 : ((W.coeff k).coeff a : E.K) ∈ (⊥ : IntermediateField ℚ E.K) := hbot ▸ ((W.coeff k).coeff a).2
    exact exists_integer_of_rational_size h_loc_23921 hτ hy h_loc_11548 ((h_cont_42 k).2 a)
  choose CoordinateComplexityBounds h_loc_6280 using fun k => exists_int_mv_polynomial_aeval_eq_mul (W.coeff k) (auxiliary_substitution_3 G g) (nonvanishing_on_closed_ball_of_frequently k)
  set m := W.natDegree
  refine ⟨-(∑ k ∈ Finset.range m, CoordinateComplexityBounds k * X none ^ (m - 1 - k)), ?_⟩
  have hsum : ∑ k ∈ Finset.range (m + 1), aeval z (W.coeff k) * u⁻¹ ^ k = 0 := by
    rw [Polynomial.eval₂_eq_sum_range] at hW
    simpa using hW
  have hmul : ∑ k ∈ Finset.range (m + 1), aeval z (W.coeff k) * u ^ (m - k) = 0 := by
    have := congrArg (· * u ^ m) hsum
    simp only [Finset.sum_mul, zero_mul] at this
    rw [← this]
    refine Finset.sum_congr rfl fun k hk => ?_
    have global_bound_of_local_estimates_1 : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have e : u ^ m = u ^ (m - k) * u ^ k := by rw [← pow_add, Nat.sub_add_cancel global_bound_of_local_estimates_1]
    have h_loc_19033 : u ≠ 0 := hu0
    rw [e, inv_pow]
    field_simp
  have hlast : aeval z (W.coeff m) = 1 := by
    rw [show W.coeff m = 1 from h_monic_17.coeff_natDegree, map_one]
  rw [Finset.sum_range_succ, hlast, Nat.sub_self, pow_zero, mul_one] at hmul
  simp only [map_neg, map_sum, map_mul, map_pow, aeval_X, h_loc_6280]
  have h_loc_5629 : ∀ k ∈ Finset.range m, u * ((auxiliary_substitution_3 G g : E.K) * aeval z (W.coeff k) * z none ^ (m - 1 - k)) =
      (auxiliary_substitution_3 G g : E.K) * (aeval z (W.coeff k) * u ^ (m - k)) := by
    intro k hk
    have global_bound_of_local_estimates_1 : m - k = (m - 1 - k) + 1 := by have := Finset.mem_range.mp hk; omega
    rw [global_bound_of_local_estimates_1, pow_succ]
    ring
  rw [mul_neg, Finset.mul_sum, Finset.sum_congr rfl h_loc_5629, ← Finset.mul_sum]
  have h1 : ∑ k ∈ Finset.range m, aeval z (W.coeff k) * u ^ (m - k) = -1 := by linear_combination hmul
  rw [h1]
  ring

theorem finite_place_aeval_int_mv_polynomial_le_one {F ι : Type} [Field F] [NumberField F] (w : FinitePlace F)
    (P : MvPolynomial ι ℤ) (v : ι → F) (wed_100 : ∀ b, w (v b) ≤ 1) : w (aeval v P) ≤ 1 := by
  have := MvPolynomial.eval₂_mem (s := (valuation_approximation_property_1.x_loc_15.finite_place_valuation_subring w).toSubring)
    (f := algebraMap ℤ F) (p := P) (v := v) (fun a _ => by rw [eq_intCast]; exact intCast_mem _ _) wed_100
  exact this

end polynomial_growth_condition_4

open polynomial_growth_condition_4 in
theorem number_field_specialization_condition_holds_1 : number_field_specialization_condition_2 := by
  classical
  intro G G' blo_104 hT E g r N Λ ξ hF H
  have hG := blo_104.1
  have h_loc_23921 : Pol_100.EquivariantRadialContraction G := hT.1
  set Z := Finset.univ.filter fun v : SmoothCoordinateFrame r N => ξ v ≠ 0 with int_109
  have h_le_7478 : g ≤ G' g := by simpa using iterate_le_majorant blo_104 g (n := 0) (by norm_num)
  refine ⟨∏ v ∈ Z, X v, auxiliary_substitution_3 G g, ?_, ?_, Nat.factorial_pos _, auxiliary_substitution_le_of_theta_locus blo_104 g, ?_⟩
  · have hb := Bounded_1.witt_filtration_finset_prod Z (fun v => (X v : MvPolynomial (SmoothCoordinateFrame r N) ℤ)) (g := 1) (fun v _ => degree_coeff_bound_variable v)
    refine hb.mono ?_
    have : Z.card ≤ g := (Finset.card_filter_le _ _).trans (by simpa using hF.2.1)
    omega
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun v wed_100 => by simpa [int_109] using wed_100
  · intro F _ _ x hs hxh w hw hint
    have hxv : ∀ v, ξ v ≠ 0 ↔ x v ≠ 0 := by
      intro v
      constructor
      · intro wed_100
        rw [map_prod] at hxh
        simpa using Finset.prod_ne_zero_iff.mp hxh v (by simp [int_109, wed_100])
      · intro hxv wed_100
        exact hxv (by simpa using hs (X v) (by simpa using wed_100))
    obtain ⟨o, ho, hxo, hl⟩ := hint
    by_contra hno
    push_neg at hno
    have h_loc_15855 : ∀ k : Fin N × Fin (r + 1), Λ k.2 = ∅ → x (some k.1, k.2) ≠ 0 →
        ∃ l, w (x (some k.1, k.2)) < w (x (some k.1, l)) := by
      intro k hk eva_108
      by_contra h
      push_neg at h
      exact hno k.1 ⟨k.2, hk, eva_108, h⟩
    choose! ch hch using h_loc_15855
    have h_loc_23709 : ξ (none, o) ≠ 0 := (hxv _).2 hxo
    set S := exists_small_separating_set Λ ξ with hS
    have h_le_2334 : ∀ k ∈ S, Λ k.2 = ∅ ∧ x (some k.1, k.2) ≠ 0 := fun k hk => ⟨hk.1, (hxv _).1 hk.2⟩
    have hpos : ∀ a : F, a ≠ 0 → 0 < w a := fun a ha =>
      lt_of_le_of_ne (apply_nonneg w _) (Ne.symm ((map_ne_zero w).mpr ha))
    have h_ne_zero_1263 : ∀ k ∈ S, x (some k.1, ch k) ≠ 0 := by
      intro k hk h0
      have := hch k (h_le_2334 k hk).1 (h_le_2334 k hk).2
      rw [h0, map_zero] at this
      exact absurd this (not_lt.mpr (apply_nonneg w _))
    have h_ne_zero_1265 : ∀ k ∈ S, ξ (some k.1, ch k) ≠ 0 := fun k hk => (hxv _).2 (h_ne_zero_1263 k hk)
    obtain ⟨j₀, h_loc_18639, h_loc_21922, h_ne_188, -⟩ := H ⊤ (fun _ => trivial) ⟨o, ho, h_loc_23709, fun _ => trivial⟩
    set T := Finset.univ.filter fun k => k ∈ S with hT
    have h_ne_zero_192 : T.Nonempty := ⟨(j₀, h_loc_18639), by simp [hT, hS, exists_small_separating_set, h_loc_21922, h_ne_188]⟩
    obtain ⟨i, h_mem_2404, hmax⟩ :=
      T.exists_max_image (fun k => w (x (some k.1, k.2) / x (some k.1, ch k))) h_ne_zero_192
    have hi : i ∈ S := by simpa [hT] using h_mem_2404
    have hmem := exists_integral_coordinate Λ ξ H ho h_loc_23709 hi h_ne_zero_1265
    have hu0 : aeval (doubled_coordinates_1 ξ) (tangent_minor_polynomial S o ch i none) ≠ 0 := by
      simpa [tangent_minor_polynomial] using ⟨hi.2, h_ne_zero_1265 i hi⟩
    obtain ⟨P, hP⟩ := exists_integral_polynomial_relation h_loc_23921 hG hF S o ch i hu0 hmem
    set Q : MvPolynomial (relation_family r N) ℤ := C ((auxiliary_substitution_3 G g : ℕ) : ℤ) - X none * P with h_loc_22225
    have hQ : aeval (doubled_coordinates_1 ξ) (bind₁ (tangent_minor_polynomial S o ch i) Q) = 0 := by
      rw [aeval_bind₁]
      simp only [h_loc_22225, map_sub, map_mul, aeval_C, aeval_X, algebraMap_int_eq, eq_intCast, Int.cast_natCast, map_natCast]
      rw [← hP, sub_self]
    have hQx := specializes_of_same_support hs hxv _ hQ
    rw [aeval_bind₁] at hQx
    simp only [h_loc_22225, map_sub, map_mul, aeval_C, aeval_X, algebraMap_int_eq, eq_intCast, Int.cast_natCast, map_natCast,
      sub_eq_zero] at hQx
    set z' : relation_family r N → F := fun b => aeval (doubled_coordinates_1 x) (tangent_minor_polynomial S o ch i b) with hz'
    have hxi : x (some i.1, i.2) ≠ 0 := (h_le_2334 i hi).2
    have h_ne_zero_692 : x (some i.1, ch i) ≠ 0 := h_ne_zero_1263 i hi
    have h_lt_97 : w (z' none) < 1 := by
      have e : z' none = x (some i.1, i.2) / x (some i.1, ch i) := by simp [hz', tangent_minor_polynomial, div_eq_mul_inv]
      rw [e, map_div₀]
      exact (div_lt_one (hpos _ h_ne_zero_692)).mpr (hch i (h_le_2334 i hi).1 hxi)
    have coordinate_height_bound_one : ∀ b, w (z' b) ≤ 1 := by
      rintro (_ | (l | k))
      · exact h_lt_97.le
      · have e : z' (some (.inl l)) = x (none, l) / x (none, o) := by simp [hz', tangent_minor_polynomial, div_eq_mul_inv]
        rw [e, map_div₀]
        exact div_le_one_of_le₀ (hl l) (apply_nonneg w _)
      · by_cases hk : k ∈ S
        · have e : z' (some (.inr k)) =
              (x (some k.1, k.2) / x (some k.1, ch k)) / (x (some i.1, i.2) / x (some i.1, ch i)) := by
            simp only [hz', tangent_minor_polynomial, if_pos hk, map_mul, valuation_ratio]
            field_simp
          rw [e, map_div₀]
          exact div_le_one_of_le₀ (hmax k (by simpa [hT] using hk)) (apply_nonneg w _)
        · simp [hz', tangent_minor_polynomial, hk]
    have hle_118 := finite_place_aeval_int_mv_polynomial_le_one w P z' coordinate_height_bound_one
    have hlt : w (auxiliary_substitution_3 G g : F) < 1 := by
      rw [hQx, map_mul]
      exact (mul_le_of_le_one_right (apply_nonneg w _) hle_118).trans_lt h_lt_97
    rw [hw] at hlt
    exact lt_irrefl _ hlt

end Corollaries_1.LogCotangent_1

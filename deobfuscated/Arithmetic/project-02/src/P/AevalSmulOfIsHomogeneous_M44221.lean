module
public import P.ExistsChartForParameterFiber_M04861
public import P.LieSubalgebraReduction_M77372
public import Mathlib.RingTheory.Nullstellensatz

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
namespace local_valuation_condition_6
open MvPolynomial HomogeneousCoefficientSystem
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : HomogeneousCoefficientSystem ρ}

private theorem aeval_smul_of_is_homogeneous {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, exists_weighted_homogeneous_monic_relation]
  ring

private theorem aeval_alg_hom_apply {σ R A B : Type} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x : σ → A) (p : MvPolynomial σ R) :
    aeval (fun l => f (x l)) p = f (aeval x p) := by
  rw [← AlgHom.comp_apply, comp_aeval]

private theorem aeval_sum_elim_constants {E T : Type} [Field E] [Algebra k E] [CommRing T] [Algebra k T] [Algebra E T]
    [IsScalarTower k E T] (t : Fin (r + 1) → T) (c : Fin (r + 1) → E)
    (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :
    aeval t (aeval (Sum.elim X fun m => C (c m)) p : MvPolynomial (Fin (r + 1)) E) =
      aeval (Sum.elim t fun m => IsScalarTower.toAlgHom k E T (c m)) p := by
  have := aeval_alg_hom_apply ((aeval t).restrictScalars k : MvPolynomial (Fin (r + 1)) E →ₐ[k] T)
    (Sum.elim X fun m => C (c m)) p
  have h_loc_24996 : (fun l => ((aeval t).restrictScalars k : MvPolynomial (Fin (r + 1)) E →ₐ[k] T)
      (Sum.elim X (fun m => C (c m)) l)) = Sum.elim t fun m => IsScalarTower.toAlgHom k E T (c m) := by
    funext s
    cases s <;> simp
  rw [h_loc_24996, AlgHom.restrictScalars_apply] at this
  exact this.symm

private theorem aeval_mem_of_integral_coeffs {R K σ : Type} [CommSemiring R] [Field K] [Algebra R K] (O : ValuationSubring K)
    (hR : ∀ a, algebraMap R K a ∈ O) {z : σ → K} (hz : ∀ l, z l ∈ O) (p : MvPolynomial σ R) :
    aeval z p ∈ O := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hR a
  | add p q hp hq => simpa using O.add_mem _ _ hp hq
  | mul_X p i hp => simpa using O.mul_mem _ _ hp (hz i)

def translated_coordinate_polynomial (G : ω.CompleteProjectiveAdditionLaws) {E : Type} [Field E] [Algebra k E] (Q : MvPolynomial (Fin (r + 1)) E)
    (c : Fin (r + 1) → E) (j : Fin G.n) : MvPolynomial (Fin (r + 1)) E :=
  bind₁ (fun l => (aeval (Sum.elim X fun m => C (c m)) (G.law j l) : MvPolynomial (Fin (r + 1)) E)) Q

private theorem aeval_addition_law (G : ω.CompleteProjectiveAdditionLaws) {E T : Type} [Field E] [Algebra k E] [CommRing T]
    [Algebra k T] [Algebra E T] [IsScalarTower k E T] (Q : MvPolynomial (Fin (r + 1)) E) (c : Fin (r + 1) → E)
    (j : Fin G.n) (t : Fin (r + 1) → T) :
    aeval t (translated_coordinate_polynomial G Q c j) =
      aeval (fun l => aeval (Sum.elim t fun m => IsScalarTower.toAlgHom k E T (c m)) (G.law j l)) Q := by
  rw [translated_coordinate_polynomial, aeval_bind₁]
  simp only [aeval_sum_elim_constants]

private theorem exists_adjoin_linear_combination (G : ω.CompleteProjectiveAdditionLaws) (hρ : Homogeneous_1 ρ) {E K : Type} [Field E] [IsAlgClosed E]
    [Field K] [Algebra k E] [Algebra k K] [Algebra E K] [IsScalarTower k E K] {P : G.FieldValuedPoint K}
    {ξ : Fin (r + 1) → K} (hP : P.BaseChangeCompatibility ξ) {o : Fin (r + 1)} (ho : ω.Λ o = ∅) (h_loc_23709 : ξ o = 1)
    (S : G.FieldValuedPoint E → Prop) (Q : MvPolynomial (Fin (r + 1)) E)
    (h : ∀ (p : G.FieldValuedPoint E) (x : Fin (r + 1) → E), P.Specialises_1 E p → p.BaseChangeCompatibility x →
      ∃ (s : G.FieldValuedPoint E) (c : Fin (r + 1) → E) (j : Fin G.n), S s ∧ s.BaseChangeCompatibility c ∧
        aeval (fun l => aeval (Sum.elim x c) (G.law j l)) Q ≠ 0) :
    ∃ (n : ℕ) (b : Fin n → MvPolynomial (Fin (r + 1)) E) (s : Fin n → G.FieldValuedPoint E) (c : Fin n → Fin (r + 1) → E)
      (j : Fin n → Fin G.n), (∀ i, S (s i) ∧ (s i).BaseChangeCompatibility (c i)) ∧
      ∑ i, aeval ξ (b i) * aeval (fun l => aeval (Sum.elim ξ fun m => IsScalarTower.toAlgHom k E K (c i m))
        (G.law (j i) l)) Q = 1 := by
  classical
  let F : {t : G.FieldValuedPoint E × (Fin (r + 1) → E) × Fin G.n // S t.1 ∧ t.1.BaseChangeCompatibility t.2.1} →
      MvPolynomial (Fin (r + 1)) E := fun t => translated_coordinate_polynomial G Q t.1.2.1 t.1.2.2
  have htop : RingHom.ker (aeval ξ : MvPolynomial (Fin (r + 1)) E →ₐ[E] K) ⊔ Ideal.span (Set.range F) = ⊤ := by
    by_contra eva_108
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ eva_108
    obtain ⟨x, rfl⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.1 hM
    have hx : ∀ q : MvPolynomial (Fin (r + 1)) E, aeval ξ q = 0 → aeval x q = 0 := fun q hq =>
      (mem_vanishingIdeal_singleton_iff x q).1 (hle (Ideal.mem_sup_left (RingHom.mem_ker.2 hq)))
    have hxo : x o = 1 := by
      have := hx (X o - 1) (by simp [h_loc_23709])
      simpa [sub_eq_zero] using this
    have h_lt_1343 : ∀ i, aeval x (ρ i) = 0 := fun i => by
      have := hx (map (algebraMap k E) (ρ i))
        (by rw [aeval_map_algebraMap]; exact FieldValuedPoint.BaseChangeCompatibility.polynomial_window_estimate hρ hP i)
      rwa [aeval_map_algebraMap] at this
    obtain ⟨p, hp⟩ := FieldValuedPoint.exists_point_of_homogeneous_zero (ω := ω) hρ h_lt_1343 ⟨o, ho, by rw [hxo]; exact one_ne_zero⟩
    obtain ⟨s, c, j, hs, hc, hQ⟩ := h p x ((FieldValuedPoint.specialises_iff_vanishing hP hp h_loc_23709 hxo).2 hx) hp
    apply hQ
    have hmem : F ⟨(s, c, j), hs, hc⟩ ∈ vanishingIdeal E {x} :=
      hle (Ideal.mem_sup_right (Ideal.subset_span ⟨_, rfl⟩))
    rw [mem_vanishingIdeal_singleton_iff, aeval_addition_law] at hmem
    simpa using hmem
  have h1 : (1 : MvPolynomial (Fin (r + 1)) E) ∈
      RingHom.ker (aeval ξ : MvPolynomial (Fin (r + 1)) E →ₐ[E] K) ⊔ Ideal.span (Set.range F) := by
    rw [htop]
    exact Submodule.mem_top
  obtain ⟨a, ha, z, hz, h_loc_21498⟩ := Submodule.mem_sup.1 h1
  obtain ⟨n, f, g, rfl⟩ := Submodule.mem_span_set'.1 hz
  choose t ht using fun i => (g i).2
  refine ⟨n, f, fun i => (t i).1.1, fun i => (t i).1.2.1, fun i => (t i).1.2.2, fun i => (t i).2, ?_⟩
  have := congrArg (aeval ξ) h_loc_21498
  rw [map_add, RingHom.mem_ker.1 ha, zero_add, map_sum, map_one] at this
  rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul, map_mul, ← ht i, aeval_addition_law]

private theorem projective_addition_base_change (G : ω.CompleteProjectiveAdditionLaws) (hρ : Homogeneous_1 ρ) {E K : Type} [Field E] [IsAlgClosed E]
    [Field K] [Algebra k E] [Algebra k K] [Algebra E K] [IsScalarTower k E K] {P : G.FieldValuedPoint K}
    {ξ : Fin (r + 1) → K} (hP : P.BaseChangeCompatibility ξ) {o : Fin (r + 1)} (ho : ω.Λ o = ∅) (h_loc_23709 : ξ o ≠ 0)
    (S : G.FieldValuedPoint E → Prop) (Q : MvPolynomial (Fin (r + 1)) E) {e : ℕ} (hQ : Q.IsHomogeneous e) (he : 0 < e)
    (h : ∀ (p : G.FieldValuedPoint E) (x : Fin (r + 1) → E), P.Specialises_1 E p → p.BaseChangeCompatibility x →
      ∃ (s : G.FieldValuedPoint E) (c : Fin (r + 1) → E) (j : Fin G.n), S s ∧ s.BaseChangeCompatibility c ∧
        aeval (fun l => aeval (Sum.elim x c) (G.law j l)) Q ≠ 0) :
    ∃ iterated_ratio_closure : List (G.FieldValuedPoint E × (Fin (r + 1) → K)),
      (∀ t ∈ iterated_ratio_closure, S t.1 ∧ (P - G.map hρ (IsScalarTower.toAlgHom k E K) t.1).BaseChangeCompatibility t.2 ∧ aeval t.2 Q ≠ 0) ∧
      ∀ O : ValuationSubring K, (∀ c, algebraMap E K c ∈ O) → (∀ l, ξ l / ξ o ∈ O) →
        ∃ t ∈ iterated_ratio_closure, (∀ l, t.2 l ∈ O) ∧ (aeval t.2 Q)⁻¹ ∈ O := by
  classical
  obtain ⟨coordinate_values, hP', h_loc_1723, h_arg_10163⟩ : ∃ coordinate_values : Fin (r + 1) → K, P.BaseChangeCompatibility coordinate_values ∧ coordinate_values o = 1 ∧ ∀ l, coordinate_values l = ξ l / ξ o :=
    ⟨(ξ o)⁻¹ • ξ, hP.smul (inv_ne_zero h_loc_23709), by simp [h_loc_23709], fun l => by simp [div_eq_inv_mul]⟩
  obtain ⟨n, b, s, c, j, aev_102, hsum⟩ := exists_adjoin_linear_combination G hρ hP' ho h_loc_1723 S Q h
  obtain ⟨y, hy⟩ : ∃ y : Fin n → Fin (r + 1) → K, ∀ i, y i =
      fun l => aeval (Sum.elim coordinate_values fun m => IsScalarTower.toAlgHom k E K (c i m)) (G.law (j i) l) :=
    ⟨_, fun _ => rfl⟩
  simp only [← hy] at hsum
  have hmem : ∀ i, aeval (y i) Q ≠ 0 → (s i, y i) ∈
      (List.ofFn fun i => (s i, y i)).filter fun t => aeval t.2 Q ≠ 0 := fun i h0 =>
    List.mem_filter.2 ⟨List.mem_ofFn.2 ⟨i, rfl⟩, by simpa using h0⟩
  refine ⟨(List.ofFn fun i => (s i, y i)).filter fun t => aeval t.2 Q ≠ 0, ?_, ?_⟩
  · intro t ht
    obtain ⟨hti, h_loc_18107⟩ := List.mem_filter.1 ht
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hti
    have hQi : aeval (y i) Q ≠ 0 := by simpa using h_loc_18107
    refine ⟨(aev_102 i).1, ?_, hQi⟩
    obtain ⟨l, hl⟩ : ∃ l, y i l ≠ 0 := by
      by_contra szp_100
      push_neg at szp_100
      apply hQi
      have hy0 : y i = (0 : K) • y i := by
        funext l
        simp [szp_100 l]
      rw [hy0, aeval_smul_of_is_homogeneous hQ, zero_pow he.ne', zero_mul]
    have is_unit_of_matrix_base_change := CompleteProjectiveAdditionLaws.base_change_compatibility_map G hρ (IsScalarTower.toAlgHom k E K) (aev_102 i).2
    rw [hy i] at hl ⊢
    exact G.sound K P _ coordinate_values _ hP' is_unit_of_matrix_base_change (j i) l hl
  · intro O hO h_mem_1303
    have h_loc_6529 : ∀ a : k, algebraMap k K a ∈ O := fun a => by
      rw [IsScalarTower.algebraMap_apply k E K]
      exact hO _
    have h_mem_1530 : ∀ i l, y i l ∈ O := fun i l => by
      rw [hy i]
      refine aeval_mem_of_integral_coeffs O h_loc_6529 (fun m => ?_) _
      cases m with
      | inl m => simpa [h_arg_10163] using h_mem_1303 m
      | inr m => simpa using hO (c i m)
    have hbO : ∀ i, aeval coordinate_values (b i) ∈ O := fun i =>
      aeval_mem_of_integral_coeffs O hO (fun l => by simpa [h_arg_10163] using h_mem_1303 l) _
    have h_mem_2440 : ∀ i, aeval (y i) Q ∈ O := fun i => aeval_mem_of_integral_coeffs O hO (h_mem_1530 i) _
    by_contra hno
    push_neg at hno
    have hlt : ∀ i, O.valuation (aeval (y i) Q) < 1 := by
      intro i
      by_cases h0 : aeval (y i) Q = 0
      · rw [h0, map_zero]
        exact zero_lt_one
      · have hnot := hno (s i, y i) (hmem i h0) (h_mem_1530 i)
        refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 (h_mem_2440 i)) fun h1 => hnot ?_
        rw [← O.valuation_le_one_iff, map_inv₀, h1, inv_one]
    have wed_100 := congrArg O.valuation hsum
    rw [map_one] at wed_100
    refine (ne_of_lt ?_) wed_100
    refine O.valuation.map_sum_lt one_ne_zero fun i _ => ?_
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hbO i))) (hlt i)

theorem uniform_bound_on_compact_flats (G : ω.CompleteProjectiveAdditionLaws) (hρ : Homogeneous_1 ρ) {E K : Type} [Field E] [IsAlgClosed E] [Field K]
    [Algebra k E] [Algebra k K] [Algebra E K] [IsScalarTower k E K] {P : G.FieldValuedPoint K} {ξ : Fin (r + 1) → K}
    (hP : P.BaseChangeCompatibility ξ) (S : G.FieldValuedPoint E → Prop) (Q : MvPolynomial (Fin (r + 1)) E) {e : ℕ} (hQ : Q.IsHomogeneous e)
    (he : 0 < e)
    (h : ∀ (p : G.FieldValuedPoint E) (x : Fin (r + 1) → E), P.Specialises_1 E p → p.BaseChangeCompatibility x →
      ∃ (s : G.FieldValuedPoint E) (c : Fin (r + 1) → E) (j : Fin G.n), S s ∧ s.BaseChangeCompatibility c ∧
        aeval (fun l => aeval (Sum.elim x c) (G.law j l)) Q ≠ 0) :
    ∃ iterated_ratio_closure : List (G.FieldValuedPoint E × (Fin (r + 1) → K)),
      (∀ t ∈ iterated_ratio_closure, S t.1 ∧ (P - G.map hρ (IsScalarTower.toAlgHom k E K) t.1).BaseChangeCompatibility t.2 ∧ aeval t.2 Q ≠ 0) ∧
      ∀ O : ValuationSubring K, (∀ c, algebraMap E K c ∈ O) → IntegralAt_1 ω.Λ O ξ →
        ∃ t ∈ iterated_ratio_closure, (∀ l, t.2 l ∈ O) ∧ (aeval t.2 Q)⁻¹ ∈ O := by
  classical
  have key : ∀ o : Fin (r + 1), ∃ iterated_ratio_closure : List (G.FieldValuedPoint E × (Fin (r + 1) → K)),
      (∀ t ∈ iterated_ratio_closure, S t.1 ∧ (P - G.map hρ (IsScalarTower.toAlgHom k E K) t.1).BaseChangeCompatibility t.2 ∧ aeval t.2 Q ≠ 0) ∧
      (ω.Λ o = ∅ → ξ o ≠ 0 → ∀ O : ValuationSubring K, (∀ c, algebraMap E K c ∈ O) → (∀ l, ξ l / ξ o ∈ O) →
        ∃ t ∈ iterated_ratio_closure, (∀ l, t.2 l ∈ O) ∧ (aeval t.2 Q)⁻¹ ∈ O) := by
    intro o
    by_cases ho : ω.Λ o = ∅ ∧ ξ o ≠ 0
    · obtain ⟨iterated_ratio_closure, h1, h2⟩ := projective_addition_base_change G hρ hP ho.1 ho.2 S Q hQ he h
      exact ⟨iterated_ratio_closure, h1, fun _ _ => h2⟩
    · exact ⟨[], by simp, fun h1 h2 => (ho ⟨h1, h2⟩).elim⟩
  choose iterated_ratio_closure h_le_610 using key
  refine ⟨(List.finRange (r + 1)).flatMap iterated_ratio_closure, fun t ht => ?_, fun O hO hI => ?_⟩
  · obtain ⟨o, -, hto⟩ := List.mem_flatMap.1 ht
    exact (h_le_610 o).1 t hto
  · obtain ⟨o, ho, h_loc_23709, hl⟩ := hI
    obtain ⟨t, ht, h_mem_1748⟩ := (h_le_610 o).2 ho h_loc_23709 O hO hl
    exact ⟨t, List.mem_flatMap.2 ⟨o, List.mem_finRange o, ht⟩, h_mem_1748⟩

end local_valuation_condition_6
end Corollaries_1.LogCotangent_1

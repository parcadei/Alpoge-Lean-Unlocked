import P.Value_M39105
import P.ValuationExponentMul_M03906

noncomputable section
namespace ExplicitBounds_1.NumberFieldPlaces_1
open w_arith w_arith.PlaneModel_1
open NumberField Polynomial IntermediateField Module WithZero w_arith.D

section Constants
variable {Ω : Type} [Field Ω] [Algebra Alg_100 Ω]

private lemma place_algebra_map_le_one_2 (v : Place_1 Ω) (a : Alg_100) : v.1 (algebraMap Alg_100 Ω a) ≤ 1 := by
  rcases eq_or_ne a 0 with rfl | h
  · simp
  · exact (v.2.2 a h).le

private lemma valuation_nat_cast_eq_pow (v : Place_1 Ω) {n : ℕ} (hn : n ≠ 0) : v.1 (n : Ω) = 1 := by
  rw [← map_natCast (algebraMap Alg_100 Ω)]
  exact v.2.2 _ (Nat.cast_ne_zero.2 hn)

private lemma valuation_int_cast (v : Place_1 Ω) {n : ℤ} (hn : n ≠ 0) : v.1 (n : Ω) = 1 := by
  rw [← map_intCast (algebraMap Alg_100 Ω)]
  exact v.2.2 _ (Int.cast_ne_zero.2 hn)

private lemma valuation_of_scaled_product {v : Place_1 Ω} {e : ℕ} {j : ℤ} {s g : Ω} (he : e ≠ 0)
    (hs : v.1 s = exp (-e : ℤ)) (h : v.1 (e * s * g) = exp (-j)) : v.1 g = exp (e - j) := by
  rw [map_mul, map_mul, valuation_nat_cast_eq_pow v he, one_mul, hs] at h
  calc v.1 g = exp (e : ℤ) * (exp (-e : ℤ) * v.1 g) := by
        rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
    _ = exp (e - j) := by rw [h, ← exp_add, sub_eq_add_neg]

end Constants

private lemma foldl_add_1 {α β : Type} [Add α] (f : α → β → α)
    (hf : ∀ u u' p, f (u + u') p = f u p + f u' p)
    (l : List β) (w w' : α) : l.foldl f (w + w') = l.foldl f w + l.foldl f w' := by
  induction l generalizing w w' with
  | nil => rfl
  | cons p l ih => simp only [List.foldl_cons, hf, ih]

private lemma foldl_smul {α β γ : Type} [SMul γ α] (f : α → β → α) (a : γ)
    (hf : ∀ u p, f (a • u) p = a • f u p) (l : List β) (w : α) :
    l.foldl f (a • w) = a • l.foldl f w := by
  induction l generalizing w with
  | nil => rfl
  | cons p l ih => simp only [List.foldl_cons, hf, ih]

namespace FixedPairDecomposition
variable {Ω : Type} [Field Ω] [Algebra Alg_100 Ω] (C : FixedPairDecomposition Ω)

def derivation_estimate_of_squarefree : Set (Place_1 Ω) := {v | ∃ b e, C.Over v b e ∧ 2 ≤ e}

theorem coefficient_map_add (ρ : Ω) (N M : ℕ) (w w' : Ω) :
    C.map_coefficients_of_algebra_compatibility ρ N M (w + w') = C.map_coefficients_of_algebra_compatibility ρ N M w + C.map_coefficients_of_algebra_compatibility ρ N M w' := by
  refine foldl_add_1 _ (fun u u' p => ?_) _ w w'
  rw [map_add]
  ring

theorem coefficient_map_smul (ρ : Ω) (N M : ℕ) (a : Alg_100) (w : Ω) :
    C.map_coefficients_of_algebra_compatibility ρ N M (a • w) = a • C.map_coefficients_of_algebra_compatibility ρ N M w := by
  refine foldl_smul _ a (fun u p => ?_) _ w
  rw [C.d.map_smul]
  simp only [Algebra.smul_def]
  ring

theorem valuation_le_one_of_is_integral_of_bounded {v : Place_1 Ω} (wed_100 : v.1 C.t ≤ 1) {f : Ω}
    (hf : IsIntegral (Algebra.adjoin Alg_100 {C.t}) f) : v.1 f ≤ 1 := by
  have hA : ∀ x ∈ Algebra.adjoin Alg_100 {C.t}, v.1 x ≤ 1 := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x h => rw [Set.mem_singleton_iff.1 h]; exact wed_100
    | algebraMap r => exact place_algebra_map_le_one_2 v r
    | add x y _ _ hx hy => exact v.1.map_add_le hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_le_one' hx hy
  let φ : Algebra.adjoin Alg_100 {C.t} →+* v.1.integer :=
    { toFun := fun x => ⟨x, hA x x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact (Valuation.integer.integers v.1).mem_of_integral (hf.map_of_comp_eq φ (RingHom.id Ω) rfl)

theorem valuation_derivative_le_ramification (h_le_986 : number_field_extension_condition_21) {v : Place_1 Ω} {b : Alg_100} {e : ℕ}
    (wed_100 : C.Over v b e) {f : Ω} (hf : v.1 f ≤ 1) : v.1 (C.d f) ≤ exp (e - 1 : ℤ) := by
  have : has_bounded_polynomial_representation.V.Mie_100 Alg_100 Ω := ⟨⟨C.t, C.transcendental, C.finite⟩⟩
  obtain ⟨a, ha⟩ := has_bounded_polynomial_representation.V.exists_residue_representative (k := Alg_100) (F := Ω) v hf
  have h_loc_24226 : C.d (f - algebraMap Alg_100 Ω a) = C.d f := by rw [map_sub, C.d.map_algebraMap, sub_zero]
  rcases eq_or_ne (f - algebraMap Alg_100 Ω a) 0 with h0 | h0
  · rw [← h_loc_24226, h0, map_zero, map_zero]
    exact zero_le
  obtain ⟨j, hj⟩ : ∃ j : ℤ, v.1 (f - algebraMap Alg_100 Ω a) = exp (-j) :=
    ⟨-log (v.1 (f - algebraMap Alg_100 Ω a)), by rw [neg_neg, exp_log ((_root_.map_ne_zero _).2 h0)]⟩
  have hj1 : 1 ≤ j := by
    have h := ha
    rw [hj, ← exp_zero, exp_lt_exp] at h
    omega
  have h_loc_11716 : v.1 ((j : Ω) * (f - algebraMap Alg_100 Ω a)) = v.1 (f - algebraMap Alg_100 Ω a) := by
    rw [map_mul, valuation_int_cast v (by omega), one_mul]
  have h2 : v.1 (e * (C.t - algebraMap Alg_100 Ω b) * C.d (f - algebraMap Alg_100 Ω a)) = exp (-j) := by
    rw [← hj, ← h_loc_11716]
    apply Valuation.map_eq_of_sub_lt
    rw [h_loc_11716]
    exact h_le_986 Ω C v b e j _ wed_100 hj
  rw [h_loc_24226] at h2
  rw [valuation_of_scaled_product wed_100.1.ne' wed_100.2 h2, exp_le_exp]
  omega

theorem valuation_derivative_uniformizer (h_le_986 : number_field_extension_condition_21) {v : Place_1 Ω} {b : Alg_100} {e : ℕ}
    (wed_100 : C.Over v b e) {f : Ω} (hf : v.1 f = exp (-1 : ℤ)) :
    v.1 (C.d f) = exp (e - 1 : ℤ) := by
  have h_loc_11716 : v.1 (((1 : ℤ) : Ω) * f) = v.1 f := by rw [Int.cast_one, one_mul]
  have h2 : v.1 (e * (C.t - algebraMap Alg_100 Ω b) * C.d f) = exp (-1 : ℤ) := by
    rw [← hf, ← h_loc_11716]
    apply Valuation.map_eq_of_sub_lt
    rw [h_loc_11716]
    exact h_le_986 Ω C v b e 1 f wed_100 hf
  exact valuation_of_scaled_product wed_100.1.ne' wed_100.2 h2
end FixedPairDecomposition

theorem subsingleton_valuation_drop {Ω : Type} [Field Ω] [Algebra Alg_100 Ω] (v : Place_1 Ω)
    (x z : Ω) (k : ℤ) (hx : v.1 x = exp k) : {c : Alg_100 | v.1 (x + c • z) < exp k}.Subsingleton := by
  intro c₁ h₁ c₂ h₂
  have h₁' : v.1 (x + c₁ • z) < exp k := h₁
  have h₂' : v.1 (x + c₂ • z) < exp k := h₂
  by_contra eva_108
  have hz : v.1 z < exp k := by
    have h := Valuation.map_sub_lt v.1 h₁' h₂'
    rwa [add_sub_add_left_eq_sub, ← sub_smul, Algebra.smul_def, map_mul,
      v.2.2 _ (sub_ne_zero.2 eva_108), one_mul] at h
  have hc : v.1 (c₁ • z) < exp k := by
    rw [Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' (place_algebra_map_le_one_2 v c₁)).trans_lt hz
  have h := Valuation.map_sub_lt v.1 h₁' hc
  rw [add_sub_cancel_right, hx] at h
  exact lt_irrefl _ h

section
variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ} (M : ProjectiveImageCriterion K δ Λ) (i : K →+* Alg_100)
  {Ω : Type} [Field Ω] [Algebra Alg_100 Ω] (C : FixedPairDecomposition Ω) (y : Ω)

theorem ProjectiveImageCriterion.integral_and_dominant_of_flat_pullback (hg : M.DifferentialCoordinateSystem i C y) :
    IsIntegral (Algebra.adjoin Alg_100 {C.t}) y := by
  let φ : 𝓞 K →+* Algebra.adjoin Alg_100 {C.t} :=
    (algebraMap Alg_100 (Algebra.adjoin Alg_100 {C.t})).comp (i.comp (algebraMap (𝓞 K) K))
  let ψ : (𝓞 K)[X] →+* Algebra.adjoin Alg_100 {C.t} :=
    eval₂RingHom φ ⟨C.t, Algebra.subset_adjoin (Set.mem_singleton _)⟩
  have hψ : (algebraMap (Algebra.adjoin Alg_100 {C.t}) Ω).comp ψ =
      eval₂RingHom (((algebraMap Alg_100 Ω).comp i).comp (algebraMap (𝓞 K) K)) C.t :=
    Polynomial.ringHom_ext (fun a => by simp [ψ, φ]) (by simp [ψ])
  refine ⟨M.g.map ψ, M.monic.map ψ, ?_⟩
  rw [eval₂_map, hψ]
  exact hg.1

theorem ProjectiveImageCriterion.residue_degree_bounds (hg : M.DifferentialCoordinateSystem i C y) : 1 ≤ C.residue_degree_eq_finrank_of_surjective ∧ C.residue_degree_eq_finrank_of_surjective ≤ δ := by
  obtain ⟨h0, -, hd⟩ := hg
  refine ⟨?_, hd ▸ M.degree⟩
  rw [hd, Nat.one_le_iff_ne_zero]
  intro h
  rw [eq_one_of_monic_natDegree_zero M.monic h] at h0
  simp [value_1] at h0

theorem ProjectiveImageCriterion.finite_exceptional_locus_card_bound (h_loc_22416 : number_field_subextension_condition_1) (hU : placewise_absolute_value_bound) (hg : M.DifferentialCoordinateSystem i C y) :
    C.derivation_estimate_of_squarefree.Finite ∧ C.derivation_estimate_of_squarefree.ncard ≤ 2 * δ ^ 4 := by
  classical
  have hφ : Function.Injective (i.comp (algebraMap (𝓞 K) K)) :=
    i.injective.comp RingOfIntegers.coe_injective
  have hP : M.Δ.map (i.comp (algebraMap (𝓞 K) K)) ≠ 0 := (Polynomial.map_ne_zero_iff hφ).2 M.ne_zero
  set S := (M.Δ.map (i.comp (algebraMap (𝓞 K) K))).roots.toFinset with h_loc_17124
  have hS : S.card ≤ 2 * δ ^ 3 := by
    have hΔ : M.Δ.natDegree ≤ 2 * δ ^ 3 := by simpa using (M.sized.2.2.1.2 0).1
    calc S.card ≤ Multiset.card (M.Δ.map (i.comp (algebraMap (𝓞 K) K))).roots :=
          Multiset.toFinset_card_le _
      _ ≤ (M.Δ.map (i.comp (algebraMap (𝓞 K) K))).natDegree := card_roots' _
      _ ≤ M.Δ.natDegree := natDegree_map_le
      _ ≤ 2 * δ ^ 3 := hΔ
  have hsub : C.derivation_estimate_of_squarefree ⊆ ⋃ b ∈ S, {v | ∃ e, C.Over v b e} := by
    rintro v ⟨b, e, wed_100, he⟩
    have hb := (hU K δ Λ M i Ω C y v b e hg wed_100 he).1
    refine Set.mem_biUnion (x := b) ?_ ⟨e, wed_100⟩
    rw [h_loc_17124, Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP, IsRoot.def, eval_map]
    simpa [value_1] using hb
  have hlo_133 : ∀ b, {v | ∃ e, C.Over v b e}.encard ≤ δ := fun b =>
    ((h_loc_22416 Ω C).2.2.1 b).trans (by exact_mod_cast (M.residue_degree_bounds i C y hg).2)
  have h_le_2274 : C.derivation_estimate_of_squarefree.encard ≤ (2 * δ ^ 4 : ℕ) :=
    calc C.derivation_estimate_of_squarefree.encard ≤ (⋃ b ∈ S, {v | ∃ e, C.Over v b e}).encard := Set.encard_le_encard hsub
      _ ≤ ∑ b ∈ S, {v | ∃ e, C.Over v b e}.encard := S.set_encard_biUnion_le _
      _ ≤ ∑ _b ∈ S, (δ : ℕ∞) := Finset.sum_le_sum fun b _ => hlo_133 b
      _ = (S.card * δ : ℕ) := by simp
      _ ≤ (2 * δ ^ 4 : ℕ) := by
        have h : S.card * δ ≤ 2 * δ ^ 4 := (Nat.mul_le_mul_right _ hS).trans_eq (by ring)
        exact_mod_cast h
  have hfin := Set.finite_of_encard_le_coe h_le_2274
  refine ⟨hfin, ?_⟩
  rw [← hfin.cast_ncard_eq] at h_le_2274
  exact_mod_cast h_le_2274
end

end ExplicitBounds_1.NumberFieldPlaces_1

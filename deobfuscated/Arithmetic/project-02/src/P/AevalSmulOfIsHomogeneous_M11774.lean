import P.PolynomialSystemAtPoint_M38215

namespace AbelianSetting_1

namespace intermediate_number_field_bound_1

open MvPolynomial

variable {k E : Type} [Field k] [Field E] [Algebra k E] {r n : ℕ} {ρ : Fin n → MvPolynomial (Fin (r + 1)) k}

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

private theorem poly_point_empty_iff {y : Fin (r + 1) → E} : poly_point_condition ρ ∅ y ↔ polynomial_system_at_point ρ y := by
  simp [poly_point_condition]

private theorem polynomial_system_smul (hρ : Corollaries_1.LogCotangent_1.Homogeneous_1 ρ) {y : Fin (r + 1) → E} (hy : polynomial_system_at_point ρ y)
    {u : E} (hu : u ≠ 0) : polynomial_system_at_point ρ (u • y) := by
  refine ⟨smul_ne_zero hu hy.1, fun i => ?_⟩
  obtain ⟨e, he⟩ := hρ i
  rw [aeval_smul_of_is_homogeneous he, hy.2 i, mul_zero]

private theorem vanishing_normalized_iff (hρ : Corollaries_1.LogCotangent_1.Homogeneous_1 ρ) {p : MvPolynomial (Fin (r + 1)) k} {e : ℕ}
    (hp : p.IsHomogeneous e) (c : Fin (r + 1)) :
    (∀ y : Fin (r + 1) → E, polynomial_system_at_point ρ y → y c = 1 → aeval y p = 0) ↔
      ∀ y : Fin (r + 1) → E, polynomial_system_at_point ρ y → aeval y (p * X c) = 0 := by
  constructor
  · intro h y hy
    rw [map_mul, aeval_X]
    by_cases hc : y c = 0
    · rw [hc, mul_zero]
    · have h1 := h _ (polynomial_system_smul hρ hy (inv_ne_zero hc)) (by simp [hc])
      rw [aeval_smul_of_is_homogeneous hp, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero hc))] at h1
      rw [h1, zero_mul]
  · intro h y hy hc
    simpa [hc] using h y hy

private theorem polynomial_system_nonvanishing_criterion (hirr : polynomial_system_realizability ρ ∅ E) {p c : MvPolynomial (Fin (r + 1)) k} {a b : ℕ}
    (hp : p.IsHomogeneous a) (hc : c.IsHomogeneous b)
    (eva_108 : ∃ y : Fin (r + 1) → E, polynomial_system_at_point ρ y ∧ aeval y c ≠ 0) :
    (∀ y : Fin (r + 1) → E, polynomial_system_at_point ρ y → aeval y (p * c) = 0) ↔
      ∀ y : Fin (r + 1) → E, polynomial_system_at_point ρ y → aeval y p = 0 := by
  constructor
  · intro h
    rcases hirr.2 p c a b hp hc fun y hy => h y (poly_point_empty_iff.1 hy) with h' | h'
    · exact fun y hy => h' y (poly_point_empty_iff.2 hy)
    · obtain ⟨y, hy, h_mem_2362⟩ := eva_108
      exact absurd (h' y (poly_point_empty_iff.2 hy)) h_mem_2362
  · intro h y hy
    rw [map_mul, h y hy, zero_mul]

private def chart_vanishing_ideal (ρ : Fin n → MvPolynomial (Fin (r + 1)) k) (E : Type) [Field E] [Algebra k E]
    (o : Fin (r + 1)) : Ideal (MvPolynomial (Fin (r + 1)) k) where
  carrier := {a | ∀ y : Fin (r + 1) → E, polynomial_system_at_point ρ y → y o = 1 → aeval y a = 0}
  add_mem' ha hb y hy h1 := by rw [map_add, ha y hy h1, hb y hy h1, add_zero]
  zero_mem' _ _ _ := map_zero _
  smul_mem' c a ha y hy h1 := by rw [smul_eq_mul, map_mul, ha y hy h1, mul_zero]

private theorem mem_chart_iff_vanishes {o : Fin (r + 1)} {a : MvPolynomial (Fin (r + 1)) k} :
    a ∈ chart_vanishing_ideal ρ E o ↔ ∀ y : Fin (r + 1) → E, polynomial_system_at_point ρ y → y o = 1 → aeval y a = 0 :=
  Iff.rfl

theorem exists_generic_evaluation (hρ : Corollaries_1.LogCotangent_1.Homogeneous_1 ρ) (hirr : polynomial_system_realizability ρ ∅ E) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ξ o = 1 ∧
      (∀ i, aeval ξ (ρ i) = 0) ∧ IntermediateField.adjoin k (Set.range ξ) = ⊤ ∧
      ∀ b, ξ b ≠ 0 → ∀ a : MvPolynomial (Fin (r + 1)) k,
        (aeval (fun l => ξ l / ξ b) a = 0 ↔ ∀ y : Fin (r + 1) → E, polynomial_system_at_point ρ y → y b = 1 → aeval y a = 0) := by
  classical
  obtain ⟨frame_residual, hy0⟩ := hirr.1
  replace hy0 : polynomial_system_at_point ρ frame_residual := poly_point_empty_iff.1 hy0
  obtain ⟨o, ho⟩ : ∃ o, frame_residual o ≠ 0 := by
    by_contra h
    push_neg at h
    exact hy0.1 (funext h)
  have hy1 : polynomial_system_at_point ρ ((frame_residual o)⁻¹ • frame_residual) := polynomial_system_smul hρ hy0 (inv_ne_zero ho)
  have h_loc_11083 : ((frame_residual o)⁻¹ • frame_residual) o = 1 := by simp [ho]
  have h_loc_23015 : ∃ y : Fin (r + 1) → E, polynomial_system_at_point ρ y ∧ aeval y (X o : MvPolynomial (Fin (r + 1)) k) ≠ 0 :=
    ⟨_, hy1, by simp [h_loc_11083]⟩
  have h_loc_10177 : ∀ (a a' : MvPolynomial (Fin (r + 1)) k) (e : ℕ), a'.IsHomogeneous e →
      (∀ x : Fin (r + 1) → E, x o = 1 → aeval x a' = aeval x a) →
      (a ∈ chart_vanishing_ideal ρ E o ↔ ∀ y : Fin (r + 1) → E, polynomial_system_at_point ρ y → aeval y a' = 0) := by
    intro a a' e he hx
    rw [mem_chart_iff_vanishes, ← polynomial_system_nonvanishing_criterion hirr he (isHomogeneous_X k o) h_loc_23015, ← vanishing_normalized_iff hρ he o]
    exact forall_congr' fun y => imp_congr_right fun _ => forall_congr' fun h1 => by rw [hx y h1]
  haveI : (chart_vanishing_ideal ρ E o).IsPrime := by
    refine ⟨?_, fun {a b} hab => ?_⟩
    · rw [Ne, Ideal.eq_top_iff_one]
      intro h
      have := mem_chart_iff_vanishes.1 h _ hy1 h_loc_11083
      rw [map_one] at this
      exact one_ne_zero this
    · obtain ⟨a', ha', hxa⟩ := Corollaries_1.LogCotangent_1.exists_homogenization_of_total_degree_le a o _ le_rfl
      obtain ⟨b', hb', hxb⟩ := Corollaries_1.LogCotangent_1.exists_homogenization_of_total_degree_le b o _ le_rfl
      rw [h_loc_10177 a a' _ ha' fun x h => hxa E x h, h_loc_10177 b b' _ hb' fun x h => hxb E x h]
      have hab' := (h_loc_10177 (a * b) (a' * b') _ (ha'.mul hb') fun x h => by
        rw [map_mul, map_mul, hxa E x h, hxb E x h]).1 hab
      rcases hirr.2 a' b' _ _ ha' hb' fun y hy => hab' y (poly_point_empty_iff.1 hy) with h | h
      · exact Or.inl fun y hy => h y (poly_point_empty_iff.2 hy)
      · exact Or.inr fun y hy => h y (poly_point_empty_iff.2 hy)
  let Q := MvPolynomial (Fin (r + 1)) k ⧸ chart_vanishing_ideal ρ E o
  let f : MvPolynomial (Fin (r + 1)) k →ₐ[k] FractionRing Q :=
    (IsScalarTower.toAlgHom k Q (FractionRing Q)).comp (Ideal.Quotient.mkₐ k _)
  have hf : ∀ p, aeval (fun l => f (X l)) p = f p := fun p => (DFunLike.congr_fun (aeval_unique f) p).symm
  have eq_zero_of_rat_mul_integral : ∀ p, f p = 0 ↔ p ∈ chart_vanishing_ideal ρ E o := by
    intro p
    simp only [f, AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, Ideal.Quotient.mkₐ_eq_mk]
    rw [map_eq_zero_iff _ (IsFractionRing.injective Q (FractionRing Q))]
    exact Ideal.Quotient.eq_zero_iff_mem
  refine ⟨FractionRing Q, inferInstance, inferInstance, o, fun l => f (X l), ?_, ?_, ?_, ?_⟩
  · rw [← sub_eq_zero, ← map_one f, ← map_sub, eq_zero_of_rat_mul_integral]
    exact fun y _ h1 => by simp [h1]
  · intro i
    rw [hf, eq_zero_of_rat_mul_integral]
    exact fun y hy _ => hy.2 i
  · rw [eq_top_iff]
    intro z _
    obtain ⟨a, s, -, rfl⟩ := IsFractionRing.div_surjective (A := Q) z
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective s
    have key : ∀ p, algebraMap Q (FractionRing Q) (Ideal.Quotient.mk _ p) ∈
        IntermediateField.adjoin k (Set.range fun l => f (X l)) := by
      intro p
      have : algebraMap Q (FractionRing Q) (Ideal.Quotient.mk _ p) = f p := rfl
      rw [this, ← hf p]
      apply IntermediateField.algebra_adjoin_le_adjoin
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨p, rfl⟩
    exact div_mem (key p) (key q)
  · intro b hb a
    obtain ⟨a', ha', hxa⟩ := Corollaries_1.LogCotangent_1.exists_homogenization_of_total_degree_le a b _ le_rfl
    have h_le_6741 : ∃ y : Fin (r + 1) → E, polynomial_system_at_point ρ y ∧ aeval y (X b : MvPolynomial (Fin (r + 1)) k) ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact hb ((eq_zero_of_rat_mul_integral _).2 fun y hy _ => hcon y hy)
    have h1 : aeval (fun l => f (X l) / f (X b)) a = (f (X b))⁻¹ ^ a.totalDegree * f a' := by
      rw [← hxa (FractionRing Q) _ (div_self hb), ← hf a']
      have : (fun l => f (X l) / f (X b)) = (f (X b))⁻¹ • fun l => f (X l) := by
        funext l
        simp [div_eq_inv_mul]
      rw [this, aeval_smul_of_is_homogeneous ha']
    rw [h1, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero hb)), eq_zero_of_rat_mul_integral, h_loc_10177 a' a' _ ha' fun _ _ => rfl,
      ← polynomial_system_nonvanishing_criterion hirr ha' (isHomogeneous_X k b) h_le_6741, ← vanishing_normalized_iff hρ ha' b]
    exact forall_congr' fun y => imp_congr_right fun _ => forall_congr' fun h1 => by rw [hxa E y h1]

theorem homogeneous_point_criterion (hρ : Corollaries_1.LogCotangent_1.Homogeneous_1 ρ) (hirr : polynomial_system_realizability ρ ∅ E)
    {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} (h_loc_23709 : ξ o = 1)
    (hξ : ∀ b, ξ b ≠ 0 → ∀ a : MvPolynomial (Fin (r + 1)) k,
      (aeval (fun l => ξ l / ξ b) a = 0 ↔ ∀ y : Fin (r + 1) → E, polynomial_system_at_point ρ y → y b = 1 → aeval y a = 0))
    {q : MvPolynomial (Fin (r + 1)) k} {m : ℕ} (hq : q.IsHomogeneous m) :
    aeval ξ q = 0 ↔ ∀ y : Fin (r + 1) → E, polynomial_system_at_point ρ y → aeval y q = 0 := by
  have ho := hξ o (by rw [h_loc_23709]; exact one_ne_zero)
  have h_loc_11991 : (fun l => ξ l / ξ o) = ξ := by
    funext l
    rw [h_loc_23709, div_one]
  have eva_108 : ∃ y : Fin (r + 1) → E, polynomial_system_at_point ρ y ∧ aeval y (X o : MvPolynomial (Fin (r + 1)) k) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have h1 := (ho 1).2 fun y hy h1 => by
      have := hcon y hy
      simp [h1] at this
    simp at h1
  have hq' := ho q
  rw [h_loc_11991] at hq'
  rw [hq', vanishing_normalized_iff hρ hq o, polynomial_system_nonvanishing_criterion hirr hq (isHomogeneous_X k o) eva_108]

end intermediate_number_field_bound_1

end AbelianSetting_1

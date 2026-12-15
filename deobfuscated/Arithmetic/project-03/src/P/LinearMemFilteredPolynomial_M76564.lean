module

public import P.PolynomialAtlasIndexCondition_M01166

@[expose] public section

namespace w_arith.scalar_extension_condition_1.FramePoleData

open Polynomial

variable {ι : Type} [DecidableEq ι]

private theorem map_indexed_coefficient_poly {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (r : ι × ι × ι × ι → R) (T : Finset ι) (i j l : ι) :
    (indexed_coefficient_poly r T i j l).map f = indexed_coefficient_poly (f ∘ r) T i j l := by
  unfold indexed_coefficient_poly
  split_ifs <;> simp

private theorem indexed_coefficient_eval_cross_ratio {k : Type} [Field k] {a : ι → k} {T : Finset ι}
    {i j l l' : ι} (ha : Function.Injective a) (hij : i ≠ j) (hi : i ∈ T) (hl : l ≠ l') :
    (indexed_coefficient_poly (cross_ratio a) T i j l').eval (cross_ratio a (l, i, j, i)) *
      (if l' ∈ T then cross_ratio a (j, i, l, l') else cross_ratio a (l', i, l', l)) = 1 := by
  have hji : a j - a i ≠ 0 := sub_ne_zero.2 (ha.ne hij.symm)
  have hll : a l - a l' ≠ 0 := sub_ne_zero.2 (ha.ne hl)
  unfold indexed_coefficient_poly
  split_ifs with h
  · simp only [eval_sub, eval_X, eval_C, cross_ratio]
    field_simp
    ring
  · have hli : a l' - a i ≠ 0 := sub_ne_zero.2 (ha.ne fun e => h (by rwa [e]))
    have hll' : a l' - a l ≠ 0 := sub_ne_zero.2 (ha.ne hl.symm)
    simp only [eval_sub, eval_one, eval_mul, eval_X, eval_C, cross_ratio]
    field_simp
    ring

private theorem aeval_indexed_coefficient_normalized {k K : Type} [Field k] [Field K] [Algebra k K] {a : ι → k}
    {T : Finset ι} {i j l : ι} (t : K) (ha : Function.Injective a) (hij : i ≠ j) (hi : i ∈ T) :
    aeval ((t - algebraMap k K (a i)) / algebraMap k K (a j - a i))
        (indexed_coefficient_poly (cross_ratio a) T i j l) =
      if l ∈ T then (t - algebraMap k K (a l)) / algebraMap k K (a j - a i)
      else (algebraMap k K (a l) - t) / algebraMap k K (a l - a i) := by
  have hinj := (algebraMap k K).injective
  have hji : algebraMap k K (a j) - algebraMap k K (a i) ≠ 0 :=
    sub_ne_zero.2 (hinj.ne (ha.ne hij.symm))
  unfold indexed_coefficient_poly
  split_ifs with h
  · simp only [map_sub, aeval_X, aeval_C, cross_ratio, map_div₀]
    field_simp
    ring
  · have hli : algebraMap k K (a l) - algebraMap k K (a i) ≠ 0 :=
      sub_ne_zero.2 (hinj.ne (ha.ne fun e => h (by rwa [e])))
    simp only [map_sub, map_one, map_mul, aeval_X, aeval_C, cross_ratio, map_div₀]
    field_simp
    ring

private theorem linear_mem_filtered_polynomial {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
    (F : AlgebraFiltration k A) {c₀ c₁ : A} (h₀ : c₀ ∈ F.level 2) (h₁ : c₁ ∈ F.level 1) :
    C c₀ + C c₁ * X ∈ filtered_polynomial_submodule F 2 := by
  refine fun m => ⟨fun hm => ?_, fun hm => ?_⟩
  · interval_cases m
    · simpa [coeff_C, coeff_C_mul_X] using h₀
    · simpa [coeff_C, coeff_C_mul_X] using h₁
    · simp
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
    simp

private theorem indexed_coefficient_level_bound {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
    (F : AlgebraFiltration k A) {r : ι × ι × ι × ι → A} {T : Finset ι} {i j l : ι}
    (combine_arithmetic_bounds : l ∈ T → r (l, i, j, i) ∈ F.level 1) (hout : l ∉ T → r (j, i, l, i) ∈ F.level 1) :
    indexed_coefficient_poly r T i j l ∈ filtered_polynomial_submodule F 2 := by
  have one_mem (n : ℕ) : (1 : A) ∈ F.level n := F.mono (Nat.zero_le n) F.one_mem
  unfold indexed_coefficient_poly
  split_ifs with h
  · convert linear_mem_filtered_polynomial F (F.mono (by norm_num) (neg_mem (combine_arithmetic_bounds h))) (one_mem 1)
      using 1
    simp [sub_eq_neg_add]
  · convert linear_mem_filtered_polynomial F (one_mem 2) (neg_mem (hout h)) using 1
    simp [sub_eq_add_neg]

theorem polynomial_finset_property_1 : indexed_coefficient_poly_map_and_level :=
  fun _ _ _ => ⟨fun _ _ _ _ => map_indexed_coefficient_poly, fun _ _ _ _ _ _ _ _ ha hij hi hl =>
    indexed_coefficient_eval_cross_ratio ha hij hi hl, fun _ _ _ _ _ _ _ _ _ _ t ha hij hi =>
    aeval_indexed_coefficient_normalized t ha hij hi, fun _ _ _ _ _ F _ _ _ _ _ combine_arithmetic_bounds hout =>
    indexed_coefficient_level_bound F combine_arithmetic_bounds hout⟩

end w_arith.scalar_extension_condition_1.FramePoleData

import P.CoreHypotheses_M83913
import P.TorusApproximationOfLinearMaps_M81413
import P.LaurentConditionOfNotMem_M61021

noncomputable section

open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.MultivariatePolynomialCoefficients

open FixedPairDecomposition

def is_prime_integral_series {A : Type} [CommRing A] (p : ℕ) (x : A⸨X⸩) : Prop := ∀ n < -(p : ℤ), x.coeff n = 0

section idempotent_transform_condition

variable {A : Type} [CommRing A] {p q : ℕ} {x y : A⸨X⸩}

theorem is_prime_integral_series.mono (h : is_prime_integral_series p x) (hpq : p ≤ q) : is_prime_integral_series q x :=
  fun n hn => h n (by omega)

theorem is_prime_integral_series.add (hx : is_prime_integral_series p x) (hy : is_prime_integral_series p y) : is_prime_integral_series p (x + y) :=
  fun n hn => by rw [HahnSeries.coeff_add, hx n hn, hy n hn, add_zero]

theorem is_prime_integral_series.fg_adjoin_and_is_transcendence_basis (hx : is_prime_integral_series p x) (hy : is_prime_integral_series p y) : is_prime_integral_series p (x - y) :=
  fun n hn => by rw [HahnSeries.coeff_sub, hx n hn, hy n hn, sub_zero]

theorem is_prime_integral_series.pol_100 {α : Type} (s : Finset α) (f : α → A⸨X⸩) (h : ∀ i ∈ s, is_prime_integral_series p (f i)) :
    is_prime_integral_series p (∑ i ∈ s, f i) :=
  fun n hn => by rw [HahnSeries.coeff_sum]; exact Finset.sum_eq_zero fun i hi => h i hi n hn

theorem is_prime_integral_series.mul (hx : is_prime_integral_series p x) (hy : is_prime_integral_series q y) : is_prime_integral_series (p + q) (x * y) := by
  intro n hn
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun weighted_polynomial_degree hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  by_cases h : weighted_polynomial_degree.1 < -(p : ℤ)
  · rw [hx _ h, zero_mul]
  · rw [hy _ (by push_cast at hn; omega), mul_zero]

theorem exists_prime_integral_series (x : A⸨X⸩) : ∃ p, is_prime_integral_series p x :=
  ⟨(-x.order).toNat, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by omega)⟩

theorem is_prime_integral_series.map {B : Type} [CommRing B] (ρ : A →+* B) (h : is_prime_integral_series p x) : is_prime_integral_series p (x.map ρ) :=
  fun n hn => by rw [HahnSeries.map_coeff, h n hn, map_zero]

theorem integral_series_of_mul [Nontrivial A] {m : ℕ} {E : A⸨X⸩} (hE : laurent_series_condition m E)
    (h : is_prime_integral_series (m + q) (E * y)) : is_prime_integral_series q y := by
  intro n hn
  by_contra eva_108
  have hy0 : y ≠ 0 := fun h0 => eva_108 (by rw [h0, HahnSeries.coeff_zero])
  have h_loc_1940 : E ≠ 0 := fun h0 => by
    have := hE.1
    rw [h0, HahnSeries.coeff_zero] at this
    exact zero_ne_one this
  have h_loc_20221 : E.order = -(m : ℤ) := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (by rw [hE.1]; exact one_ne_zero)) ?_
    by_contra hlt
    exact (HahnSeries.coeff_order_eq_zero.not.mpr h_loc_1940) (hE.2 _ (lt_of_not_ge hlt))
  have hlead : E.leadingCoeff = 1 := by rw [HahnSeries.leadingCoeff_eq, h_loc_20221, hE.1]
  have h_loc_14567 : y.order ≤ n := HahnSeries.order_le_of_coeff_ne_zero eva_108
  have key := HahnSeries.coeff_mul_order_add_order E y
  rw [hlead, one_mul, h _ (by rw [h_loc_20221]; push_cast; omega)] at key
  exact HahnSeries.leadingCoeff_ne_zero.mpr hy0 key.symm

end idempotent_transform_condition

section FixedPairDecomposition

variable {A : Type} [CommRing A] {g : ℕ} {C : FixedPairDecomposition A g}

theorem prime_integral_series_of_gap_basis (hC : C.theta_value_entry_nonvanishing) (k : ℕ) : is_prime_integral_series (max k (2 * g)) (C.f k) := by
  intro n hn
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = -(i : ℤ) := ⟨(-n).toNat, by omega⟩
  rw [FinsuppSpan_2.coeff_neg_eq_kronecker_delta hC (FinsuppSpan_2.not_gap_of_two_genus_le hC (by omega))]
  split_ifs with h
  · omega
  · rfl

theorem laurent_basis_expansion (hC : C.theta_value_entry_nonvanishing) {p : ℕ} {x : A⸨X⸩} (hx : x ∈ C.ring) (hp : is_prime_integral_series p x) :
    x = ∑ l ∈ Finset.range (p + 1), x.coeff (-(l : ℤ)) • C.f l := by
  conv_lhs => rw [(FinsuppSpan_2.mem_prime_valuation_subring_iff hC x).1 hx]
  refine finsum_eq_sum_of_support_subset _ fun l hl => ?_
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra h
  rw [Function.mem_support] at hl
  exact hl (by rw [hp _ (by omega), zero_smul])

theorem eq_zero_of_pole_coeff_zero (hC : C.theta_value_entry_nonvanishing) {p : ℕ} {x : A⸨X⸩} (hx : x ∈ C.ring) (hp : is_prime_integral_series p x)
    (h0 : ∀ l ≤ p, l ∉ C.card_mul_error_le → x.coeff (-(l : ℤ)) = 0) : x = 0 := by
  rw [laurent_basis_expansion hC hx hp]
  refine Finset.sum_eq_zero fun l hl => ?_
  by_cases hg : l ∈ C.card_mul_error_le
  · rw [hC.zero l hg, smul_zero]
  · rw [h0 l (by simp at hl; omega) hg, zero_smul]

theorem exists_laurent_division_remainder (hC : C.theta_value_entry_nonvanishing) {m : ℕ} {E : A⸨X⸩} (hE : E ∈ C.ring) (hm : laurent_series_condition m E)
    {h : A⸨X⸩} (hh : h ∈ C.ring) : ∃ q ∈ C.ring, is_prime_integral_series (m + 2 * g) (h - E * q) := by
  obtain ⟨p, hp⟩ := exists_prime_integral_series h
  induction p generalizing h with
  | zero => exact ⟨0, C.ring.zero_mem, by rw [mul_zero, sub_zero]; exact hp.mono (Nat.zero_le _)⟩
  | succ p ih =>
    by_cases hle : p + 1 ≤ m + 2 * g
    · exact ⟨0, C.ring.zero_mem, by rw [mul_zero, sub_zero]; exact hp.mono hle⟩
    set j := p + 1 - m
    have h_loc_19097 : laurent_series_condition (p + 1) (E * C.f j) := by
      have := FinsuppSpan_2.laurent_series_condition_mul hm (FinsuppSpan_2.laurent_condition_of_not_mem hC (j := j) (by omega))
      rwa [show m + j = p + 1 by omega] at this
    set c := h.coeff (-((p + 1 : ℕ) : ℤ))
    have hmem : h - c • (E * C.f j) ∈ C.ring :=
      C.ring.sub_mem hh (smul_mem_subalgebra C.ring c (C.ring.mul_mem hE (Algebra.subset_adjoin ⟨j, rfl⟩)))
    have h_loc_23654 : is_prime_integral_series p (h - c • (E * C.f j)) := by
      intro n hn
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_smul, smul_eq_mul]
      rcases lt_or_eq_of_le (show n ≤ -((p + 1 : ℕ) : ℤ) by push_cast; omega) with hlt | heq
      · rw [hp n hlt, h_loc_19097.2 n hlt, mul_zero, sub_zero]
      · rw [heq, h_loc_19097.1, mul_one, sub_self]
    obtain ⟨q, hq, hq'⟩ := ih hmem h_loc_23654
    refine ⟨q + c • C.f j, C.ring.add_mem hq (smul_mem_subalgebra C.ring c (Algebra.subset_adjoin ⟨j, rfl⟩)), ?_⟩
    have : h - E * (q + c • C.f j) = h - c • (E * C.f j) - E * q := by
      rw [laurent_series_smul_eq_mul, laurent_series_smul_eq_mul]; ring
    rw [this]; exact hq'

end FixedPairDecomposition


section LinearAlgebra

theorem span_eq_top_iff_exists_det_ne_zero {K J σ : Type} [Field K] [Fintype J] [DecidableEq J] [Finite σ]
    (v : σ → J → K) :
    Submodule.span K (Set.range v) = ⊤ ↔ ∃ e : J → σ, (Matrix.of fun i j => v (e j) i).det ≠ 0 := by
  constructor
  · intro htop
    obtain ⟨κ, a, ha, hlo_136, hli⟩ := exists_linearIndependent' K v
    have : Finite κ := Finite.of_injective a ha
    let _ : Fintype κ := Fintype.ofFinite κ
    rw [htop] at hlo_136
    let b := Module.Basis.mk hli hlo_136.ge
    have hcard : Fintype.card J = Fintype.card κ := by
      rw [← Module.finrank_fintype_fun_eq_card K, Module.finrank_eq_card_basis b]
    let eqv := Fintype.equivOfCardEq hcard
    refine ⟨a ∘ eqv, ?_⟩
    have h_linIndep_29 : LinearIndependent K (Matrix.of fun i j => v ((a ∘ eqv) j) i).col := by
      have : (Matrix.of fun i j => v ((a ∘ eqv) j) i).col = (v ∘ a) ∘ eqv := by
        funext j i; simp [Matrix.col_apply]
      rw [this]; exact hli.comp eqv eqv.injective
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_cols_iff_isUnit.mp h_linIndep_29)).ne_zero
  · rintro ⟨e, he⟩
    have hli : LinearIndependent K (v ∘ e) := by
      have h := Matrix.linearIndependent_cols_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr he))
      have : (Matrix.of fun i j => v (e j) i).col = v ∘ e := by funext j i; simp [Matrix.col_apply]
      rwa [this] at h
    have htop := hli.span_eq_top_of_card_eq_finrank' (by rw [Module.finrank_fintype_fun_eq_card])
    exact eq_top_iff.mpr (htop ▸ Submodule.span_mono (Set.range_comp_subset_range e v))

end LinearAlgebra

section Products

variable {A : Type} [CommRing A] {ι : Type}

def complex_base_fiber_tuple_term (D : ι → A⸨X⸩) (f : ℕ → A⸨X⸩) (l₀ : ι) (a b : ℕ) : Fin (a + 1) ⊕ (ι × Fin (b + 1)) → A⸨X⸩ :=
  Sum.elim (fun j => D l₀ * f j) fun p => D p.1 * f p.2

def exists_embedding_tensor_retraction (S : Finset ℕ) (P : ℕ) (x : A⸨X⸩) : {i : Fin (P + 1) // (i : ℕ) ∉ S} → A :=
  fun i => x.coeff (-((i : ℕ) : ℤ))

theorem map_indexed_complex_term {B : Type} [CommRing B] (ρ : A →+* B) (D : ι → A⸨X⸩) (f : ℕ → A⸨X⸩) (l₀ : ι)
    (a b : ℕ) (s : Fin (a + 1) ⊕ (ι × Fin (b + 1))) :
    (complex_base_fiber_tuple_term D f l₀ a b s).map ρ = complex_base_fiber_tuple_term (fun l => (D l).map ρ) (fun j => (f j).map ρ) l₀ a b s := by
  rcases s with j | ⟨l, k⟩ <;> exact map_mul (BaseChange.laurent_scalar_extension ρ) _ _

def gap_coefficient_map (K : Type) [Field K] (S : Finset ℕ) (P : ℕ) :
    K⸨X⸩ →ₗ[K] ({i : Fin (P + 1) // (i : ℕ) ∉ S} → K) where
  toFun := exists_embedding_tensor_retraction S P
  map_add' x y := by funext i; simp [exists_embedding_tensor_retraction]
  map_smul' c x := by funext i; simp [exists_embedding_tensor_retraction]

end Products

theorem span_of_integral_series {K : Type} [Field K] {g : ℕ} {C : FixedPairDecomposition K g} (hC : C.theta_value_entry_nonvanishing) {ι : Type}
    [Fintype ι] (D : ι → K⸨X⸩) (hD : ∀ l, D l ∈ C.ring) (l₀ : ι) {m d : ℕ} (hm : laurent_series_condition m (D l₀))
    (hd : ∀ l, is_prime_integral_series d (D l)) :
    Submodule.span K (Set.range fun s =>
      exists_embedding_tensor_retraction C.card_mul_error_le (m + (d + (m + 2 * g))) (complex_base_fiber_tuple_term D C.f l₀ (d + (m + 2 * g)) (m + 2 * g) s)) = ⊤ ↔
    Ideal.span (Set.range fun l => (⟨D l, hD l⟩ : C.ring)) = ⊤ := by
  classical
  set padic_matrix_set_transform := m + 2 * g with h_le_5319
  set prime_level_subgroup_1 := d + padic_matrix_set_transform with h_loc_1336
  set P := m + prime_level_subgroup_1 with hP
  have h_mem_2149 : ∀ j, C.f j ∈ C.ring := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  have h_mem_280 : ∀ s, complex_base_fiber_tuple_term D C.f l₀ prime_level_subgroup_1 padic_matrix_set_transform s ∈ C.ring := by
    rintro (j | ⟨l, k⟩)
    · exact C.ring.mul_mem (hD l₀) (h_mem_2149 _)
    · exact C.ring.mul_mem (hD l) (h_mem_2149 _)
  have h_loc_12902 : ∀ s, is_prime_integral_series P (complex_base_fiber_tuple_term D C.f l₀ prime_level_subgroup_1 padic_matrix_set_transform s) := by
    rintro (j | ⟨l, k⟩)
    · refine ((show is_prime_integral_series m (D l₀) from hm.2).mul (prime_integral_series_of_gap_basis hC j)).mono ?_
      have := j.2
      have : max (j : ℕ) (2 * g) ≤ prime_level_subgroup_1 := max_le (by omega) (by omega)
      omega
    · refine ((hd l).mul (prime_integral_series_of_gap_basis hC k)).mono ?_
      have := k.2
      have : max (k : ℕ) (2 * g) ≤ padic_matrix_set_transform := max_le (by omega) (by omega)
      omega
  constructor
  · intro htop
    have h1 : gap_coefficient_map K C.card_mul_error_le P 1 ∈ Submodule.span K
        (Set.range fun s => exists_embedding_tensor_retraction C.card_mul_error_le P (complex_base_fiber_tuple_term D C.f l₀ prime_level_subgroup_1 padic_matrix_set_transform s)) := by
      rw [htop]; exact Submodule.mem_top
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 h1
    have hy0 : (1 : K⸨X⸩) - ∑ s, a s • complex_base_fiber_tuple_term D C.f l₀ prime_level_subgroup_1 padic_matrix_set_transform s = 0 := by
      refine eq_zero_of_pole_coeff_zero hC (p := P) ?_ ?_ ?_
      · exact C.ring.sub_mem C.ring.one_mem
          (C.ring.sum_mem fun s _ => smul_mem_subalgebra C.ring _ (h_mem_280 s))
      · refine is_prime_integral_series.fg_adjoin_and_is_transcendence_basis (fun n hn => ?_) (is_prime_integral_series.pol_100 _ _ fun s _ n hn => ?_)
        · have h : n ≠ 0 := by omega
          simp [HahnSeries.coeff_one, h]
        · rw [HahnSeries.coeff_smul, h_loc_12902 s n hn, smul_zero]
      · intro l hl hg
        have := congrFun ha ⟨⟨l, by omega⟩, hg⟩
        simp only [Finset.sum_apply, Pi.smul_apply, gap_coefficient_map, LinearMap.coe_mk, AddHom.coe_mk, exists_embedding_tensor_retraction,
          smul_eq_mul] at this
        rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum]
        simp only [HahnSeries.coeff_smul, smul_eq_mul]
        rw [this, sub_self]
    have bounded_field_representation_one : (1 : C.ring) = ∑ s, algebraMap K C.ring (a s) * ⟨_, h_mem_280 s⟩ := by
      apply Subtype.ext
      rw [Subalgebra.coe_one, AddSubmonoidClass.coe_finsetSum]
      refine (sub_eq_zero.mp hy0).trans (Finset.sum_congr rfl fun s _ => ?_)
      rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, laurent_series_smul_eq_mul]
    rw [Ideal.eq_top_iff_one, bounded_field_representation_one]
    refine Ideal.sum_mem _ fun s _ => Ideal.mul_mem_left _ _ ?_
    rcases s with j | ⟨l, k⟩
    · have : (⟨complex_base_fiber_tuple_term D C.f l₀ prime_level_subgroup_1 padic_matrix_set_transform (Sum.inl j), h_mem_280 _⟩ : C.ring) =
          ⟨D l₀, hD l₀⟩ * ⟨C.f j, h_mem_2149 j⟩ := Subtype.ext rfl
      rw [this]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨l₀, rfl⟩)
    · have : (⟨complex_base_fiber_tuple_term D C.f l₀ prime_level_subgroup_1 padic_matrix_set_transform (Sum.inr (l, k)), h_mem_280 _⟩ : C.ring) =
          ⟨D l, hD l⟩ * ⟨C.f k, h_mem_2149 k⟩ := Subtype.ext rfl
      rw [this]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨l, rfl⟩)
  · intro htop
    have hlo_136 : ∀ x ∈ C.ring, is_prime_integral_series P x →
        x ∈ Submodule.span K (Set.range (complex_base_fiber_tuple_term D C.f l₀ prime_level_subgroup_1 padic_matrix_set_transform)) := by
      intro x hx hxp
      have hxI : (⟨x, hx⟩ : C.ring) ∈ Ideal.span (Set.range fun l => (⟨D l, hD l⟩ : C.ring)) :=
        by rw [htop]; exact Submodule.mem_top
      obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 hxI
      have hc' : x = ∑ l, (c l : K⸨X⸩) * D l := by
        have := congrArg Subtype.val hc
        rw [AddSubmonoidClass.coe_finsetSum] at this
        exact this.symm
      choose q hq hqp using fun l => exists_laurent_division_remainder hC (hD l₀) hm (c l).2
      set Q := ∑ l, q l * D l with h_loc_22225
      have h_loc_24338 : x = D l₀ * Q + ∑ l, ((c l : K⸨X⸩) - D l₀ * q l) * D l := by
        rw [hc', h_loc_22225, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ => by ring
      have h_mem_1190 : ∑ l, ((c l : K⸨X⸩) - D l₀ * q l) * D l ∈
          Submodule.span K (Set.range (complex_base_fiber_tuple_term D C.f l₀ prime_level_subgroup_1 padic_matrix_set_transform)) := by
        refine Submodule.sum_mem _ fun l _ => ?_
        have hr := laurent_basis_expansion hC (C.ring.sub_mem (c l).2 (C.ring.mul_mem (hD l₀) (hq l))) (hqp l)
        rw [hr, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
        refine Submodule.sum_mem _ fun k _ => ?_
        have : ((c l : K⸨X⸩) - D l₀ * q l).coeff (-((k : ℕ) : ℤ)) • C.f k * D l =
            ((c l : K⸨X⸩) - D l₀ * q l).coeff (-((k : ℕ) : ℤ)) • complex_base_fiber_tuple_term D C.f l₀ prime_level_subgroup_1 padic_matrix_set_transform (Sum.inr (l, k)) := by
          simp only [complex_base_fiber_tuple_term, Sum.elim_inr]
          rw [laurent_series_smul_eq_mul, laurent_series_smul_eq_mul]; ring
        rw [this]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
      have h_loc_24275 : is_prime_integral_series (d + padic_matrix_set_transform) (∑ l, ((c l : K⸨X⸩) - D l₀ * q l) * D l) :=
        is_prime_integral_series.pol_100 _ _ fun l _ => ((hqp l).mul (hd l)).mono (by omega)
      have h_loc_25165 : Q ∈ C.ring := C.ring.sum_mem fun l _ => C.ring.mul_mem (hq l) (hD l)
      have h_loc_21863 : is_prime_integral_series prime_level_subgroup_1 Q := by
        refine integral_series_of_mul hm ?_
        have : D l₀ * Q = x - ∑ l, ((c l : K⸨X⸩) - D l₀ * q l) * D l := by
          rw [h_loc_24338]; ring
        rw [this]
        exact hxp.fg_adjoin_and_is_transcendence_basis (h_loc_24275.mono (by omega))
      rw [h_loc_24338]
      refine Submodule.add_mem _ ?_ h_mem_1190
      rw [laurent_basis_expansion hC h_loc_25165 h_loc_21863, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      refine Submodule.sum_mem _ fun j _ => ?_
      have : D l₀ * (Q.coeff (-((j : ℕ) : ℤ)) • C.f j) =
          Q.coeff (-((j : ℕ) : ℤ)) • complex_base_fiber_tuple_term D C.f l₀ prime_level_subgroup_1 padic_matrix_set_transform (Sum.inl j) := by
        simp only [complex_base_fiber_tuple_term, Sum.elim_inl]
        rw [laurent_series_smul_eq_mul, laurent_series_smul_eq_mul]; ring
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    rw [eq_top_iff, ← (Pi.basisFun K _).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hfi := Submodule.apply_mem_span_image_of_mem_span (gap_coefficient_map K C.card_mul_error_le P)
      (hlo_136 (C.f i) (h_mem_2149 _) ((prime_integral_series_of_gap_basis hC i).mono (max_le (by have := i.1.2; omega) (by omega))))
    rw [← Set.range_comp] at hfi
    have co_mul_vec_eq_map_of_real_mul_vec : gap_coefficient_map K C.card_mul_error_le P (C.f i) = Pi.basisFun K _ i := by
      funext i'
      simp only [Pi.basisFun_apply, gap_coefficient_map, LinearMap.coe_mk, AddHom.coe_mk, exists_embedding_tensor_retraction]
      rw [FinsuppSpan_2.coeff_neg_eq_kronecker_delta hC i'.2, Pi.single_apply]
      congr 1
      exact propext ⟨fun h => Subtype.ext (Fin.ext h), fun h => by rw [h]⟩
    rw [← co_mul_vec_eq_map_of_real_mul_vec]
    exact hfi

theorem exists_finite_laurent_test_family {R : Type} [CommRing R] {g : ℕ} {C : FixedPairDecomposition R g} (hC : C.theta_value_entry_nonvanishing) {ι : Type}
    [Fintype ι] (D : ι → R⸨X⸩) (hD : ∀ l, D l ∈ C.ring) (l₀ : ι) {m : ℕ} (hm : laurent_series_condition m (D l₀)) :
    ∃ (r : ℕ) (δ : Fin r → R), ∀ (L : Type) [Field L] (ρ : R →+* L), (∃ k, ρ (δ k) ≠ 0) ↔
      Ideal.span (Set.range fun l =>
        (⟨(D l).map ρ, BaseChange.map_mem_decomposition_ring ρ (hD l)⟩ : (C.map ρ).ring)) = ⊤ := by
  classical
  choose p hp using fun l => exists_prime_integral_series (D l)
  set d := ∑ l, p l
  have hd : ∀ l, is_prime_integral_series d (D l) := fun l =>
    (hp l).mono (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
  set padic_matrix_set_transform := m + 2 * g
  set prime_level_subgroup_1 := d + padic_matrix_set_transform
  set P := m + prime_level_subgroup_1
  let M : ({i : Fin (P + 1) // (i : ℕ) ∉ C.card_mul_error_le} → Fin (prime_level_subgroup_1 + 1) ⊕ (ι × Fin (padic_matrix_set_transform + 1))) →
      Matrix {i : Fin (P + 1) // (i : ℕ) ∉ C.card_mul_error_le} {i : Fin (P + 1) // (i : ℕ) ∉ C.card_mul_error_le} R :=
    fun e => Matrix.of fun i j => exists_embedding_tensor_retraction C.card_mul_error_le P (complex_base_fiber_tuple_term D C.f l₀ prime_level_subgroup_1 padic_matrix_set_transform (e j)) i
  refine ⟨Fintype.card _, fun k => (M ((Fintype.equivFin _).symm k)).det, fun L _ ρ => ?_⟩
  have h_loc_22077 : laurent_series_condition m ((D l₀).map ρ) :=
    ⟨by rw [HahnSeries.map_coeff, hm.1, map_one], fun n hn => by rw [HahnSeries.map_coeff, hm.2 n hn, map_zero]⟩
  rw [← span_of_integral_series (BaseChange.normalized_gap_basis_map ρ hC) (fun l => (D l).map ρ) _ l₀ h_loc_22077
    (fun l => (hd l).map ρ)]
  change (∃ k, _) ↔ Submodule.span L (Set.range fun s => exists_embedding_tensor_retraction C.card_mul_error_le P
    (complex_base_fiber_tuple_term (fun l => (D l).map ρ) (fun j => (C.f j).map ρ) l₀ prime_level_subgroup_1 padic_matrix_set_transform s)) = ⊤
  rw [span_eq_top_iff_exists_det_ne_zero]
  have key : ∀ e, ρ (M e).det = (Matrix.of fun i j => exists_embedding_tensor_retraction C.card_mul_error_le P
      (complex_base_fiber_tuple_term (fun l => (D l).map ρ) (fun j => (C.f j).map ρ) l₀ prime_level_subgroup_1 padic_matrix_set_transform (e j)) i).det := by
    intro e
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, M, exists_embedding_tensor_retraction]
    rw [← HahnSeries.map_coeff, map_indexed_complex_term]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨_, (key _) ▸ hk⟩
  · rintro ⟨e, he⟩
    refine ⟨Fintype.equivFin _ e, ?_⟩
    show ρ (M ((Fintype.equivFin _).symm (Fintype.equivFin _ e))).det ≠ 0
    rw [Equiv.symm_apply_apply, key]
    exact he

end w_arith.PolynomialLinearAlgebra_1.Genus_1.MultivariatePolynomialCoefficients

module
public import P.AffineRatioCover_M31523

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open Matrix Height w_arith.V.weighted_order_bound
open Fintype (card)

private theorem rational_place_norm_eq (hPL : is_surjective_mod_prime.AbsoluteValueExtensionLaws) (w : Option Nat.Primes) (x : ℚ) :
    rational_place_norm w x = is_surjective_mod_prime.exists_alg_closed_valuation_extension w x :=
  (hPL.1 w x).symm

private theorem rational_place_norm_mul_2 (hPL : is_surjective_mod_prime.AbsoluteValueExtensionLaws) (w : Option Nat.Primes) (x y : ℚ) :
    rational_place_norm w (x * y) = rational_place_norm w x * rational_place_norm w y := by
  simp only [rational_place_norm_eq hPL, map_mul]

private theorem rational_place_norm_nonneg (hPL : is_surjective_mod_prime.AbsoluteValueExtensionLaws) (w : Option Nat.Primes) (x : ℚ) :
    0 ≤ rational_place_norm w x := by
  rw [rational_place_norm_eq hPL]
  exact AbsoluteValue.nonneg _ _

private theorem rational_place_norm_pos (hPL : is_surjective_mod_prime.AbsoluteValueExtensionLaws) (w : Option Nat.Primes) {x : ℚ}
    (hx : x ≠ 0) : 0 < rational_place_norm w x := by
  rw [rational_place_norm_eq hPL]
  exact AbsoluteValue.pos _ hx

private theorem sup_place_norm_mul (hPL : is_surjective_mod_prime.AbsoluteValueExtensionLaws) {ι : Type} (w : Option Nat.Primes)
    (c : ℚ) (x : ι → ℚ) : ⨆ a, rational_place_norm w (c * x a) = rational_place_norm w c * ⨆ a, rational_place_norm w (x a) := by
  simp_rw [rational_place_norm_mul_2 hPL]
  exact (Real.mul_iSup_of_nonneg (rational_place_norm_nonneg hPL w c) _).symm

private theorem rational_place_norm_le_sup {ι : Type} [Finite ι] (w : Option Nat.Primes) (x : ι → ℚ)
    (a : ι) : rational_place_norm w (x a) ≤ ⨆ b, rational_place_norm w (x b) :=
  le_ciSup (f := fun b => rational_place_norm w (x b)) (Set.finite_range fun b => rational_place_norm w (x b)).bddAbove a

private theorem sup_rational_place_norm_pos (hPL : is_surjective_mod_prime.AbsoluteValueExtensionLaws) {ι : Type} [Finite ι]
    (w : Option Nat.Primes) {x : ι → ℚ} (hx : x ≠ 0) : 0 < ⨆ a, rational_place_norm w (x a) := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hx
  exact (rational_place_norm_pos hPL w ha).trans_le (rational_place_norm_le_sup w x a)

private theorem exists_primitive_integer_scaling {ι : Type} [Fintype ι] [Nonempty ι] {x : ι → ℚ}
    (hx : x ≠ 0) :
    ∃ (c : ℚ) (y : ι → ℤ), c ≠ 0 ∧ c • x = ((↑) : ℤ → ℚ) ∘ y ∧ Finset.univ.gcd y = 1 := by
  classical
  set D : ℕ := ∏ a, (x a).den with h_arg_1973
  have hD : (D : ℚ) ≠ 0 := by
    rw [h_arg_1973]; push_cast
    exact Finset.prod_ne_zero_iff.mpr fun a _ => by exact_mod_cast (x a).den_nz
  have hint : ∀ a, ∃ n : ℤ, (D : ℚ) * x a = n := fun a => by
    obtain ⟨k, hk⟩ : (x a).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ a)
    refine ⟨(x a).num * k, ?_⟩
    calc (D : ℚ) * x a = (k : ℚ) * (x a * (x a).den) := by rw [hk]; push_cast; ring
      _ = (((x a).num * k : ℤ) : ℚ) := by rw [Rat.mul_den_eq_num]; push_cast; ring
  choose y₀ hy₀ using hint
  obtain ⟨y, hy, hg⟩ := Finset.extract_gcd y₀ Finset.univ_nonempty
  have hg0 : Finset.univ.gcd y₀ ≠ 0 := by
    intro h
    apply hx
    funext a
    have h1 := Finset.gcd_eq_zero_iff.mp h a (Finset.mem_univ a)
    have h2 := hy₀ a
    rw [h1, Int.cast_zero] at h2
    exact (mul_eq_zero.mp h2).resolve_left hD
  refine ⟨D / ((Finset.univ.gcd y₀ : ℤ) : ℚ), y, div_ne_zero hD (by exact_mod_cast hg0), ?_, hg⟩
  funext a
  have h_ne_zero_260 : ((Finset.univ.gcd y₀ : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hg0
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply]
  rw [div_mul_eq_mul_div, hy₀ a, hy a (Finset.mem_univ a)]
  push_cast
  field_simp

private theorem sup_prime_norm_primitive {ι : Type} [Fintype ι] [Nonempty ι]
    (q : Nat.Primes) {y : ι → ℤ} (hy : Finset.univ.gcd y = 1) :
    ⨆ a, rational_place_norm (some q) (y a : ℚ) = 1 := by
  have := Fact.mk q.2
  have hle : ∀ a, rational_place_norm (some q) (y a : ℚ) ≤ 1 := fun a => by
    change ((padicNorm q (y a : ℚ) : ℚ) : ℝ) ≤ 1
    exact_mod_cast padicNorm.of_int (y a)
  obtain ⟨a, ha⟩ : ∃ a, ¬ ((q : ℕ) : ℤ) ∣ y a := by
    by_contra! h
    have : ((q : ℕ) : ℤ) ∣ Finset.univ.gcd y := Finset.dvd_gcd fun a _ => h a
    rw [hy] at this
    exact q.2.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) this)
  refine le_antisymm (ciSup_le hle)
    ((le_of_eq ?_).trans (rational_place_norm_le_sup (some q) (fun b => (y b : ℚ)) a))
  change (1 : ℝ) = ((padicNorm q (y a : ℚ) : ℚ) : ℝ)
  rw [(padicNorm.int_eq_one_iff (y a)).mpr ha]
  simp

private theorem log_sup_norm_of_integer_tuple {ι : Type} [Fintype ι] [Nonempty ι] {y : ι → ℤ}
    (hy : Finset.univ.gcd y = 1) : ∑ᶠ w : Option Nat.Primes, Real.log (⨆ a, rational_place_norm w (y a : ℚ)) =
      Real.log ((⨆ a, |y a| : ℤ) : ℝ) := by
  rw [finsum_eq_single _ none fun w hw => ?_]
  · congr 1
    rw [Finite.map_iSup_of_monotone _ (Int.cast_mono (R := ℝ))]
    refine iSup_congr fun a => ?_
    change |((y a : ℚ) : ℝ)| = ((|y a| : ℤ) : ℝ)
    push_cast
    rfl
  · obtain ⟨q, rfl⟩ := Option.ne_none_iff_exists'.mp hw
    rw [sup_prime_norm_primitive q hy, Real.log_one]

private theorem finite_support_log_sup_norm_1 (hPL : is_surjective_mod_prime.AbsoluteValueExtensionLaws) {ι : Type} [Finite ι]
    {x : ι → ℚ} (hx : x ≠ 0) :
    (Function.support fun w : Option Nat.Primes => Real.log (⨆ a, rational_place_norm w (x a))).Finite := by
  classical
  have := Fintype.ofFinite ι
  have : Nonempty ι := by
    obtain ⟨a, -⟩ := Function.ne_iff.mp hx
    exact ⟨a⟩
  obtain ⟨c, y, hc, h_mem_2362, hy⟩ := exists_primitive_integer_scaling hx
  have hfin := (hPL.2.2 c hc).1
  refine (hfin.union (Set.finite_singleton (none : Option Nat.Primes))).subset fun w hw => ?_
  by_contra hnot
  simp only [Set.mem_union, Function.mem_support, Set.mem_singleton_iff, not_or, not_not] at hnot
  apply hw
  obtain ⟨q, rfl⟩ := Option.ne_none_iff_exists'.mp hnot.2
  have h1 : ⨆ a, rational_place_norm (some q) (c * x a) = 1 := by
    have := sup_prime_norm_primitive q hy
    rw [← this]
    refine iSup_congr fun a => ?_
    rw [show c * x a = (c • x) a from rfl, h_mem_2362]
    rfl
  rw [sup_place_norm_mul hPL] at h1
  have hpos := rational_place_norm_pos hPL (some q) hc
  have hc1 : rational_place_norm (some q) c = 1 := by
    have := hnot.1
    rcases lt_trichotomy (rational_place_norm (some q) c) 1 with h | h | h
    · exact absurd this (Real.log_neg hpos h).ne
    · exact h
    · exact absurd this (Real.log_pos h).ne'
  rw [hc1, one_mul] at h1
  change Real.log (⨆ a, rational_place_norm (some q) (x a)) = 0
  rw [h1, Real.log_one]

private theorem finsum_log_sup_eq_height (hPL : is_surjective_mod_prime.AbsoluteValueExtensionLaws) {ι : Type} [Finite ι]
    {x : ι → ℚ} (hx : x ≠ 0) :
    ∑ᶠ w : Option Nat.Primes, Real.log (⨆ a, rational_place_norm w (x a)) = logHeight x := by
  classical
  have := Fintype.ofFinite ι
  have : Nonempty ι := by
    obtain ⟨a, -⟩ := Function.ne_iff.mp hx
    exact ⟨a⟩
  obtain ⟨c, y, hc, h_mem_2362, hy⟩ := exists_primitive_integer_scaling hx
  obtain ⟨hfin, hsum, -⟩ := hPL.2.2 c hc
  have hy' : (fun a => (y a : ℚ)) = c • x := by rw [h_mem_2362]; rfl
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ w : Option Nat.Primes,
      Real.log (⨆ a, rational_place_norm w (x a)) = Real.log (⨆ a, rational_place_norm w (y a : ℚ)) - Real.log (rational_place_norm w c) := by
    intro w
    have : ⨆ a, rational_place_norm w (y a : ℚ) = rational_place_norm w c * ⨆ a, rational_place_norm w (x a) := by
      rw [← sup_place_norm_mul hPL]
      refine iSup_congr fun a => ?_
      rw [show (y a : ℚ) = (fun b => (y b : ℚ)) a from rfl, hy']
      rfl
    rw [this, Real.log_mul (rational_place_norm_pos hPL w hc).ne' (sup_rational_place_norm_pos hPL w hx).ne']
    ring
  have h_loc_21860 : (fun a => (y a : ℚ)) ≠ 0 := by
    rw [hy']
    exact smul_ne_zero hc hx
  simp_rw [exists_ad_nilpotent_eigenvector_of_row_pairings]
  rw [finsum_sub_distrib (finite_support_log_sup_norm_1 hPL h_loc_21860) hfin, hsum, sub_zero,
    log_sup_norm_of_integer_tuple hy, ← logHeight_smul_eq_logHeight x hc, h_mem_2362,
    Rat.logHeight_eq_max_abs_of_gcd_eq_one hy]

private def rational_family_condition {ν τ : Type} (x : τ → ν → ℚ) (n : τ → ℕ) (j : ℕ) (S : Set τ) : Prop :=
  (∀ t ∈ S, n t < j) ∧
    (∀ t ∈ S, ∀ t', n t' < j → x t' ∉ Submodule.span ℚ (x '' S) → n t ≤ n t') ∧
    ∀ k, Submodule.span ℚ (x '' {t | n t < k}) ≤ Submodule.span ℚ (x '' S) →
      Submodule.span ℚ (x '' {t | n t < k}) ≤ Submodule.span ℚ (x '' {t | t ∈ S ∧ n t < k})

private theorem exists_vector_outside_span {ν τ : Type} (x : τ → ν → ℚ) (n : τ → ℕ) (j : ℕ) {m : ℕ}
    (c : Fin m → τ) (hli : LinearIndependent ℚ (x ∘ c)) (hg : rational_family_condition x n j (Set.range c))
    (h : ¬ Submodule.span ℚ (x '' {t | n t < j}) ≤ Submodule.span ℚ (x '' Set.range c)) :
    ∃ t₀ : τ, LinearIndependent ℚ (x ∘ (Fin.cons t₀ c : Fin (m + 1) → τ)) ∧
      rational_family_condition x n j (Set.range (Fin.cons t₀ c : Fin (m + 1) → τ)) := by
  classical
  set P := Submodule.span ℚ (x '' Set.range c) with hP
  have hex : ∃ k, ∃ t, n t = k ∧ n t < j ∧ x t ∉ P := by
    rw [Submodule.span_le] at h
    obtain ⟨v, ⟨t, ht, rfl⟩, wed_100⟩ := Set.not_subset.mp h
    exact ⟨n t, t, rfl, ht, wed_100⟩
  obtain ⟨t₀, hk₀, degree_budget, hP₀⟩ := Nat.find_spec hex
  have stable_subspace_of_commuting_span : ∀ t, n t < j → x t ∉ P → n t₀ ≤ n t := fun t ht wed_100 => by
    rw [hk₀]
    exact Nat.find_min' hex ⟨t, rfl, ht, wed_100⟩
  have hrange : Set.range (Fin.cons t₀ c : Fin (m + 1) → τ) = insert t₀ (Set.range c) :=
    Fin.range_cons t₀ c
  refine ⟨t₀, ?_, ?_⟩
  · rw [Fin.comp_cons, linearIndependent_finCons]
    exact ⟨hli, by rwa [Set.range_comp]⟩
  rw [hrange]
  have hle_118 : P ≤ Submodule.span ℚ (x '' insert t₀ (Set.range c)) :=
    Submodule.span_mono (Set.image_mono (Set.subset_insert _ _))
  refine ⟨?_, ?_, ?_⟩
  · rintro t (rfl | ht)
    · exact degree_budget
    · exact hg.1 t ht
  · rintro t (rfl | ht) t' ht' wed_100
    · exact stable_subspace_of_commuting_span t' ht' fun h => wed_100 (hle_118 h)
    · exact hg.2.1 t ht t' ht' fun h => wed_100 (hle_118 h)
  · intro k hk
    by_cases h_le_515 : k ≤ n t₀
    · have hei_109 : Submodule.span ℚ (x '' {t | n t < k}) ≤ P := by
        rw [Submodule.span_le]
        rintro _ ⟨t, ht, rfl⟩
        by_contra wed_100
        have := stable_subspace_of_commuting_span t (lt_of_lt_of_le ht (h_le_515.trans degree_budget.le)) wed_100
        exact absurd (lt_of_lt_of_le ht h_le_515) (not_lt.mpr this)
      refine (hg.2.2 k hei_109).trans (Submodule.span_mono (Set.image_mono ?_))
      rintro t ⟨ht, exists_spanning_coordinates⟩
      exact ⟨Set.mem_insert_of_mem _ ht, exists_spanning_coordinates⟩
    · refine hk.trans (Submodule.span_mono (Set.image_mono ?_))
      intro t ht
      refine ⟨ht, ?_⟩
      rcases ht with rfl | ht
      · exact lt_of_not_ge h_le_515
      · exact lt_of_le_of_lt (hg.2.1 t ht t₀ degree_budget hP₀) (lt_of_not_ge h_le_515)

private theorem exists_independent_filtered_extension {ν τ : Type} [Fintype ν] (x : τ → ν → ℚ) (n : τ → ℕ)
    (j d : ℕ) : ∀ (m : ℕ) (c : Fin m → τ), card ν - m ≤ d → LinearIndependent ℚ (x ∘ c) →
      rational_family_condition x n j (Set.range c) → ∃ (m' : ℕ) (c' : Fin m' → τ),
        LinearIndependent ℚ (x ∘ c') ∧ rational_family_condition x n j (Set.range c') ∧
        Submodule.span ℚ (x '' {t | n t < j}) ≤ Submodule.span ℚ (x '' Set.range c') := by
  induction d with
  | zero =>
    intro m c hd hli hg
    by_cases h : Submodule.span ℚ (x '' {t | n t < j}) ≤ Submodule.span ℚ (x '' Set.range c)
    · exact ⟨m, c, hli, hg, h⟩
    obtain ⟨t₀, h_linIndep_29, -⟩ := exists_vector_outside_span x n j c hli hg h
    have hcard : m + 1 ≤ card ν := by simpa using h_linIndep_29.fintype_card_le_finrank
    omega
  | succ d ih =>
    intro m c hd hli hg
    by_cases h : Submodule.span ℚ (x '' {t | n t < j}) ≤ Submodule.span ℚ (x '' Set.range c)
    · exact ⟨m, c, hli, hg, h⟩
    obtain ⟨t₀, h_linIndep_29, hg'⟩ := exists_vector_outside_span x n j c hli hg h
    have hcard : m + 1 ≤ card ν := by simpa using h_linIndep_29.fintype_card_le_finrank
    exact ih (m + 1) (Fin.cons t₀ c) (by omega) h_linIndep_29 hg'

private theorem filtered_span_le_selected_span {ν τ : Type} [Finite ν] (x : τ → ν → ℚ) (n : τ → ℕ) (j : ℕ) :
    ∃ (m : ℕ) (c : Fin m → τ), LinearIndependent ℚ (x ∘ c) ∧ rational_family_condition x n j (Set.range c) ∧
      Submodule.span ℚ (x '' {t | n t < j}) ≤ Submodule.span ℚ (x '' Set.range c) := by
  have := Fintype.ofFinite ν
  refine exists_independent_filtered_extension x n j (card ν) 0 Fin.elim0 (by omega)
    linearIndependent_empty_type ⟨?_, ?_, ?_⟩
  · rintro t ⟨i, -⟩
    exact i.elim0
  · rintro t ⟨i, -⟩
    exact i.elim0
  · intro k hk
    refine hk.trans (Submodule.span_mono (Set.image_mono ?_))
    rintro t ⟨i, -⟩
    exact i.elim0

private theorem image_filtered_composition {ν τ : Type} (x : τ → ν → ℚ) (n : τ → ℕ) {m : ℕ} (c : Fin m → τ)
    (k : ℕ) : (x ∘ c) '' {i | n (c i) < k} = x '' {t | t ∈ Set.range c ∧ n t < k} := by
  ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range, Function.comp_apply]
  constructor
  · rintro ⟨i, hk, rfl⟩
    exact ⟨c i, ⟨⟨i, rfl⟩, hk⟩, rfl⟩
  · rintro ⟨t, ⟨⟨i, rfl⟩, hk⟩, rfl⟩
    exact ⟨i, hk, rfl⟩

private theorem selected_coordinate_span_bound {ν τ : Type} {x : τ → ν → ℚ} {n : τ → ℕ} {j m : ℕ} {c : Fin m → τ}
    (hg : rational_family_condition x n j (Set.range c))
    (commuting_matrix_polynomial_relation : Submodule.span ℚ (x '' {t | n t < j}) ≤ Submodule.span ℚ (x '' Set.range c))
    (i : Fin m) : Submodule.span ℚ (x '' {t | n t < n (c i)}) ≤
      Submodule.span ℚ ((x ∘ c) '' {k | n (c k) < n (c i)}) := by
  rw [image_filtered_composition]
  refine hg.2.2 _ (le_trans (Submodule.span_mono (Set.image_mono ?_)) commuting_matrix_polynomial_relation)
  intro t ht
  exact lt_trans ht (hg.1 _ ⟨i, rfl⟩)

private theorem det_submatrix_eq_of_row_operation {ν : Type} {m : ℕ} (X Y : Fin m → ν → ℚ)
    (b : Fin m → ℕ) (h : ∀ i, Y i - X i ∈ Submodule.span ℚ (X '' {k | b k < b i})) (I : Fin m → ν) :
    ((Matrix.of Y).submatrix id I).det = ((Matrix.of X).submatrix id I).det := by
  classical
  choose a ha using fun i => (Finsupp.mem_span_image_iff_linearCombination ℚ).mp (h i)
  let N : Matrix (Fin m) (Fin m) ℚ := Matrix.of fun i k => a i k
  have hN : ∀ i k, b i ≤ b k → N i k = 0 := fun i k hik => by
    by_contra eva_108
    have := (Finsupp.mem_supported ℚ _).mp (ha i).1 (Finsupp.mem_support_iff.mpr eva_108)
    exact absurd this (not_lt.mpr hik)
  have hY : Matrix.of Y = (1 + N) * Matrix.of X := by
    ext i l
    have hl := congrFun (ha i).2 l
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)] at hl
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hl
    simp only [Matrix.add_apply, Matrix.of_apply, Matrix.mul_apply, N, add_mul,
      Finset.sum_add_distrib, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    linarith
  have hT : (1 + N)ᵀ.BlockTriangular b := by
    intro i k hki
    rw [transpose_apply, Matrix.add_apply, one_apply_ne (fun h => lt_irrefl _ (h ▸ hki)),
      hN k i hki.le, zero_add]
  have dif_105 : (1 + N).det = 1 := by
    rw [← det_transpose, hT.det]
    refine Finset.prod_eq_one fun a _ => ?_
    have : (1 + N)ᵀ.toSquareBlock b a = 1 := by
      ext ⟨i, hi⟩ ⟨k, hk⟩
      rw [toSquareBlock_def, of_apply, transpose_apply, Matrix.add_apply,
        hN k i (le_of_eq (hk.trans hi.symm)), add_zero]
      by_cases hik : i = k
      · subst hik
        simp
      · rw [one_apply_ne (Ne.symm hik), one_apply_ne fun h => hik (congrArg Subtype.val h)]
    rw [this, det_one]
  have hsub : (Matrix.of Y).submatrix id I = (1 + N) * (Matrix.of X).submatrix id I := by
    rw [hY]
    rfl
  rw [hsub, det_mul, dif_105, one_mul]

private theorem independent_evaluation_criterion {ν : Type} [Finite ν] {m : ℕ} (B : Matrix (Fin m) ν ℚ)
    (hB : LinearIndependent ℚ B.row) : ∃ I : Fin m → ν, (B.submatrix id I).det ≠ 0 := by
  classical
  have := Fintype.ofFinite ν
  have hinj : Function.Injective Bᵀ.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v wed_100
    have hsum : ∑ i, v i • B.row i = 0 := by
      ext l
      have := congrFun wed_100 l
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, transpose_apply,
        Pi.zero_apply] at this
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.row]
      rw [← this]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    exact funext (Fintype.linearIndependent_iff.mp hB v hsum)
  have hrank : Bᵀ.rank = m := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  have htop : Submodule.span ℚ (Set.range Bᵀ.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_row, hrank, Module.finrank_fin_fun]
  obtain ⟨κ, a, -, hlo_136, hli⟩ := exists_linearIndependent' ℚ Bᵀ.row
  have : Finite κ := hli.finite
  let : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = m := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hli, Set.finrank, hlo_136, htop, finrank_top,
      Module.finrank_fin_fun]
  let σ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ σ, ?_⟩
  have h_linIndep_29 : LinearIndependent ℚ (Bᵀ.submatrix (a ∘ σ) id).row := hli.comp σ σ.injective
  have := ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_rows_iff_isUnit.mp h_linIndep_29)).ne_zero
  rwa [← det_transpose, transpose_submatrix, transpose_transpose] at this

private theorem filtered_witt_matrix_bound (hPL : is_surjective_mod_prime.AbsoluteValueExtensionLaws) (w : Option Nat.Primes) {m : ℕ}
    (Z : Matrix (Fin m) (Fin m) ℚ) (c : Fin m → ℝ) (int_109 : ∀ i l, rational_place_norm w (Z i l) ≤ c i) :
    rational_place_norm w Z.det ≤ w.elim (m.factorial : ℝ) (fun _ => 1) * ∏ i, c i := by
  have h_loc_5629 : ∀ σ : Equiv.Perm (Fin m),
      is_surjective_mod_prime.exists_alg_closed_valuation_extension w (((Equiv.Perm.sign σ : ℤ) : ℚ) * ∏ i, Z (σ i) i) ≤ ∏ i, c i := by
    intro σ
    have hs : is_surjective_mod_prime.exists_alg_closed_valuation_extension w ((Equiv.Perm.sign σ : ℤ) : ℚ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [map_mul, hs, one_mul, map_prod]
    calc ∏ i, is_surjective_mod_prime.exists_alg_closed_valuation_extension w (Z (σ i) i) ≤ ∏ i, c (σ i) :=
          Finset.prod_le_prod₀ (fun i _ => AbsoluteValue.nonneg _ _) fun i _ => by
            rw [← rational_place_norm_eq hPL]
            exact int_109 _ _
      _ = ∏ i, c i := Equiv.prod_comp σ c
  rw [rational_place_norm_eq hPL, det_apply']
  rcases w with _ | q
  · refine (AbsoluteValue.sum_le _ _ _).trans ?_
    calc _ ≤ ∑ _σ : Equiv.Perm (Fin m), ∏ i, c i := Finset.sum_le_sum fun σ _ => h_loc_5629 σ
      _ = (m.factorial : ℝ) * ∏ i, c i := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  · refine (IsNonarchimedean.apply_sum_univ_le (hPL.2.1 q)).trans ?_
    change _ ≤ 1 * ∏ i, c i
    rw [one_mul]
    exact ciSup_le h_loc_5629

private theorem log_factorial_le_square_1 {m N : ℕ} (hm : m ≤ N) :
    Real.log m.factorial ≤ (N : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · simp only [Nat.factorial_zero, Nat.cast_one, Real.log_one]
    positivity
  have h1 : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
  have hmN : (m : ℝ) ≤ N := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  calc Real.log m.factorial ≤ Real.log ((m : ℝ) ^ m) :=
        Real.log_le_log (by exact_mod_cast Nat.factorial_pos m) h1
    _ = m * Real.log m := Real.log_pow _ _
    _ ≤ m * m := mul_le_mul_of_nonneg_left (Real.log_le_self hm0) hm0
    _ ≤ (N : ℝ) ^ 2 := by nlinarith

theorem rational_independence_criterion : prime_dimension_condition := by
  intro hPL ν τ _ x n j ψ δ hψ hδ hyp
  classical
  obtain ⟨m, c, hli, hg, commuting_matrix_polynomial_relation⟩ := filtered_span_le_selected_span x n j
  have hle : Submodule.span ℚ (x '' Set.range c) ≤ Submodule.span ℚ (x '' {t | n t < j}) := by
    refine Submodule.span_mono (Set.image_mono ?_)
    rintro _ ⟨i, rfl⟩
    exact hg.1 _ ⟨i, rfl⟩
  refine ⟨m, c, fun i => hg.1 _ ⟨i, rfl⟩, hli, by rw [Set.range_comp]; exact le_antisymm hle commuting_matrix_polynomial_relation,
    ?_⟩
  set S : ℕ := ∑ i, n (c i) with hS
  set D : (Fin m → ν) → ℚ := fun I => ((Matrix.of (x ∘ c)).submatrix id I).det with h_arg_1973
  have hD : D ≠ 0 := by
    obtain ⟨I, hI⟩ := independent_evaluation_criterion (Matrix.of (x ∘ c)) hli
    exact fun h => hI (congrFun h I)
  have h_le_1552 : m ≤ card ν := by simpa using hli.fintype_card_le_finrank
  set E : ℝ := Real.log m.factorial + S * Real.log δ with hE
  have hloc : ∀ w : Option Nat.Primes, Real.log (⨆ I, rational_place_norm w (D I)) ≤
      m * Real.log (⨆ l, rational_place_norm w (ψ l)) + w.elim E fun _ => 0 := by
    intro w
    obtain ⟨M, hM⟩ : ∃ M, M = ⨆ l, rational_place_norm w (ψ l) := ⟨_, rfl⟩
    rw [← hM]
    have h_lt_1269 : 0 < M := hM ▸ sup_rational_place_norm_pos hPL w hψ
    have h_loc_13456 : ∀ l, rational_place_norm w (ψ l) ≤ M := fun l => hM ▸ rational_place_norm_le_sup w ψ l
    choose y hy1 hy2 using fun i => hyp w M h_loc_13456 (c i) (hg.1 _ ⟨i, rfl⟩)
    have hbound : ∀ I, rational_place_norm w (D I) ≤ w.elim (m.factorial : ℝ) (fun _ => 1) *
        (M ^ m * (w.elim δ fun _ => 1) ^ S) := by
      intro I
      have heq : D I = ((Matrix.of y).submatrix id I).det :=
        (det_submatrix_eq_of_row_operation (x ∘ c) y (n ∘ c) (fun i => selected_coordinate_span_bound hg commuting_matrix_polynomial_relation i (hy1 i)) I).symm
      rw [heq]
      have := filtered_witt_matrix_bound hPL w ((Matrix.of y).submatrix id I)
        (fun i => M * (w.elim δ fun _ => 1) ^ n (c i)) (fun i l => hy2 i (I l))
      rwa [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.prod_pow_eq_pow_sum] at this
    have hsup : ⨆ I, rational_place_norm w (D I) ≤ w.elim (m.factorial : ℝ) (fun _ => 1) *
        (M ^ m * (w.elim δ fun _ => 1) ^ S) := by
      obtain ⟨I₀, -⟩ := Function.ne_iff.mp hD
      have : Nonempty (Fin m → ν) := ⟨I₀⟩
      exact ciSup_le hbound
    have hpos : 0 < ⨆ I, rational_place_norm w (D I) := sup_rational_place_norm_pos hPL w hD
    refine (Real.log_le_log hpos hsup).trans (le_of_eq ?_)
    rcases w with _ | q
    · change Real.log ((m.factorial : ℝ) * (M ^ m * δ ^ S)) = (m : ℝ) * Real.log M + E
      rw [Real.log_mul (by exact_mod_cast (Nat.factorial_pos m).ne')
          (mul_pos (pow_pos h_lt_1269 _) (pow_pos hδ _)).ne',
        Real.log_mul (pow_pos h_lt_1269 _).ne' (pow_pos hδ _).ne', Real.log_pow, Real.log_pow, hE]
      ring
    · change Real.log (1 * (M ^ m * 1 ^ S)) = (m : ℝ) * Real.log M + 0
      rw [one_mul, one_pow, mul_one, Real.log_pow, add_zero]
  have h_loc_1280 := finite_support_log_sup_norm_1 hPL hD
  have h_loc_13834 := finite_support_log_sup_norm_1 hPL hψ
  have h_loc_16865 :
      (Function.support fun w : Option Nat.Primes => w.elim E fun _ => (0 : ℝ)).Finite := by
    refine (Set.finite_singleton none).subset fun w hw => ?_
    rcases w with _ | q
    · rfl
    · exact absurd rfl hw
  have h_loc_8314 : (Function.support fun w : Option Nat.Primes =>
      (m : ℝ) * Real.log (⨆ l, rational_place_norm w (ψ l))).Finite :=
    h_loc_13834.subset (Function.support_mul_subset_right (fun _ => (m : ℝ))
      fun w => Real.log (⨆ l, rational_place_norm w (ψ l)))
  have hsum := finsum_le_finsum h_loc_1280 (h_loc_8314.union h_loc_16865 |>.subset (Function.support_add _ _)) hloc
  rw [finsum_add_distrib h_loc_8314 h_loc_16865, ← mul_finsum, finsum_log_sup_eq_height hPL hψ,
    finsum_eq_single (fun w : Option Nat.Primes => w.elim E fun _ => (0 : ℝ)) none
    fun w hw => ?_] at hsum
  · have h_le_5527 := log_factorial_le_square_1 h_le_1552
    change logHeight D ≤ _
    rw [← finsum_log_sup_eq_height hPL hD]
    have hsum' : ∑ᶠ w : Option Nat.Primes, Real.log (⨆ I, rational_place_norm w (D I)) ≤
        m * logHeight ψ + E := hsum
    rw [hE] at hsum'
    linarith
  · rcases w with _ | q
    · exact absurd rfl hw
    · rfl

end w_arith.V.number_field_polynomial_2

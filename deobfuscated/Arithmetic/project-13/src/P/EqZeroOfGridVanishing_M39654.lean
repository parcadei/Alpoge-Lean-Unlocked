import P.SmoothDiscriminantChart_M72512

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData witt_vector_mv_polynomial_eval)
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)
open Fintype (card)

namespace is_homogeneous_relation

private theorem witt_init_coeff {p : ℕ} {R : Type} [CommRing R] (x : WittVector p R) (j i : ℕ) :
    (WittVector.init j x).coeff i = if i < j then x.coeff i else 0 := by
  simp only [WittVector.init, WittVector.select, WittVector.coeff_mk]
  split_ifs <;> rfl

private theorem witt_tail_coeff {p : ℕ} {R : Type} [CommRing R] (x : WittVector p R) (j i : ℕ) :
    (WittVector.tail j x).coeff i = if j ≤ i then x.coeff i else 0 := by
  simp only [WittVector.tail, WittVector.select, WittVector.coeff_mk]
  split_ifs <;> rfl

private theorem witt_add_coeff_eq_init_add_coeff {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    (Y U : WittVector p R) (j : ℕ) :
    (Y + U).coeff j = (Y + WittVector.init j U).coeff j + U.coeff j := by
  set Z := Y + WittVector.init j U with int_109
  have h1 : Y + U = WittVector.init j Z + (WittVector.tail j Z + WittVector.tail j U) := by
    rw [← add_assoc, WittVector.init_add_tail, int_109, add_assoc, WittVector.init_add_tail]
  have hz : ∀ x : WittVector p R, WittVector.tail j x =
      WittVector.verschiebung^[j] ((WittVector.tail j x).shift j) := fun x =>
    WittVector.eq_iterate_verschiebung fun i hi => by simp [witt_tail_coeff, Nat.not_le.mpr hi]
  have hV : WittVector.tail j Z + WittVector.tail j U = WittVector.verschiebung^[j]
      ((WittVector.tail j Z).shift j + (WittVector.tail j U).shift j) := by
    rw [iterate_map_add, ← hz, ← hz]
  have hsum : ∀ i < j, (WittVector.tail j Z + WittVector.tail j U).coeff i = 0 := fun i hi => by
    rw [hV]; exact WittVector.iterate_verschiebung_coeff_eq_zero _ hi
  have hj : (WittVector.tail j Z + WittVector.tail j U).coeff j = Z.coeff j + U.coeff j := by
    have := WittVector.iterate_verschiebung_coeff
      ((WittVector.tail j Z).shift j + (WittVector.tail j U).shift j) j 0
    rw [zero_add] at this
    rw [hV, this, WittVector.add_coeff_zero, WittVector.shift_coeff, WittVector.shift_coeff,
      add_zero,
      witt_tail_coeff, witt_tail_coeff]
    simp only [le_refl, ↓reduceIte]
  rw [h1, WittVector.coeff_add_of_disjoint, hj, witt_init_coeff]
  · simp only [lt_irrefl, ↓reduceIte, zero_add]
  intro n
  by_cases hn : n < j
  · exact Or.inr (hsum n hn)
  · left; rw [witt_init_coeff]; simp only [hn, ↓reduceIte]

section h_arg_2534
variable {V K : Type} [Field K]

private theorem coeff_eq_zero_of_unsupported_variable {s : Set V} {P : MvPolynomial V K}
    (hP : P ∈ supported K s) {b : V →₀ ℕ} {v : V} (wed_100 : v ∉ s) (hb : b v ≠ 0) : P.coeff b = 0 := by
  by_contra h
  rw [mem_supported] at hP
  exact wed_100 (hP ((mem_vars_iff_mem_support v).mpr
    ⟨b, mem_support_iff.mpr h, Finsupp.mem_support_iff.mpr hb⟩))

private theorem coeff_shifted_power_mul {s : Set V} {v : V} (wed_100 : v ∉ s) {h P : MvPolynomial V K}
    (hh : h ∈ supported K s) (hP : P ∈ supported K s) {i k : ℕ} (hik : i ≤ k) {b' : V →₀ ℕ}
    (hb' : b' v = 0) :
    ((X v + h) ^ i * P).coeff (b' + Finsupp.single v k) = if i = k then P.coeff b' else 0 := by
  rw [add_pow, Finset.sum_mul, coeff_sum]
  have h_loc_5629 : ∀ r ∈ Finset.range (i + 1),
      (X v ^ r * h ^ (i - r) * (i.choose r : MvPolynomial V K) * P).coeff
        (b' + Finsupp.single v k) = if r = k then P.coeff b' else 0 := by
    intro r hr
    have hri : r ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hQ : h ^ (i - r) * (i.choose r : MvPolynomial V K) * P ∈ supported K s :=
      Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hh _)
        (Subalgebra.natCast_mem _ _)) hP
    rw [show X v ^ r * h ^ (i - r) * (i.choose r : MvPolynomial V K) * P =
      X v ^ r * (h ^ (i - r) * (i.choose r : MvPolynomial V K) * P) by ring, X_pow_eq_monomial,
      coeff_monomial_mul']
    have hle : Finsupp.single v r ≤ b' + Finsupp.single v k := by
      intro u
      by_cases hu : u = v
      · subst hu; simp [hb', hri.trans hik]
      · classical
        simp [Ne.symm hu]
    simp only [hle, ↓reduceIte, one_mul]
    by_cases hrk : r = k
    · subst hrk
      have hi : i = r := le_antisymm hik hri
      subst hi
      simp
    · simp only [hrk, ↓reduceIte]
      apply coeff_eq_zero_of_unsupported_variable hQ wed_100
      simp only [Finsupp.coe_tsub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply, hb',
        Finsupp.single_eq_same, zero_add]
      omega
  rw [Finset.sum_congr rfl h_loc_5629, Finset.sum_ite_eq' (Finset.range (i + 1)) k]
  by_cases hik' : i = k
  · subst hik'; simp
  · have hk : k ∉ Finset.range (i + 1) := fun hk =>
      hik' (le_antisymm hik (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    simp only [hik', hk, ↓reduceIte]

end h_arg_2534

section h_arg_8645
variable {V K : Type} [Field K]

private def lead (f : MvPolynomial V K) (v : V) (k : ℕ) : MvPolynomial V K :=
  ∑ b ∈ f.support.filter (fun b => b v = k), monomial (b.erase v) (f.coeff b)

private theorem supported_of_erased_monomials {s : Set V} {v : V} (wed_100 : v ∉ s)
    (σ : MvPolynomial V K →ₐ[K] MvPolynomial V K)
    (h_loc_8803 : σ (X v) - X v ∈ supported K s) {f : MvPolynomial V K}
    (hf : ∀ b ∈ f.support, ∀ c : K, σ (monomial (b.erase v) c) ∈ supported K s)
    {k : ℕ} (hk : ∀ b ∈ f.support, b v ≤ k) {b' : V →₀ ℕ} (hb' : b' v = 0) :
    (σ f).coeff (b' + Finsupp.single v k) = (σ (lead f v k)).coeff b' := by
  classical
  have hmono : ∀ (b : V →₀ ℕ) (c : K), σ (monomial b c) =
      (X v + (σ (X v) - X v)) ^ b v * σ (monomial (b.erase v) c) := by
    intro b c
    rw [add_sub_cancel, ← map_pow, ← map_mul, X_pow_eq_monomial, monomial_mul_monomial, one_mul,
      Finsupp.single_add_erase]
  conv_lhs => rw [f.as_sum, map_sum]
  rw [coeff_sum, lead, map_sum, coeff_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [hmono, coeff_shifted_power_mul wed_100 h_loc_8803 (hf b hb _) (hk b hb) hb']

private theorem map_mem_supported_of_triangular (key : V → ℕ) (σ : MvPolynomial V K →ₐ[K] MvPolynomial V K)
    (hσ : ∀ u, σ (X u) - X u ∈ supported K {w | key w < key u}) (t : ℕ) {P : MvPolynomial V K}
    (hP : P ∈ supported K {w | key w < t}) : σ P ∈ supported K {w | key w < t} := by
  rw [supported_eq_adjoin_X] at hP
  have : (Algebra.adjoin K (X '' {w | key w < t})).map σ ≤ supported K {w | key w < t} := by
    rw [AlgHom.map_adjoin, Algebra.adjoin_le_iff]
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    have h1 : σ (X u) = X u + (σ (X u) - X u) := by ring
    rw [h1]
    refine Subalgebra.add_mem _ (X_mem_supported.mpr hu) ?_
    exact supported_mono (fun w (hw : key w < key u) => lt_trans hw hu) (hσ u)
  exact this ⟨P, hP, rfl⟩

end h_arg_8645

section Induction
variable {V K : Type} [Field K]

private theorem weight_add_single (ω : V → ℕ) (b : V →₀ ℕ) (v : V) (k : ℕ) :
    Finsupp.weight ω (b + Finsupp.single v k) = Finsupp.weight ω b + k * ω v := by
  rw [map_add]
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]

private theorem triangular_action_support_bound (key : V → ℕ) (hinj : Function.Injective key) (N : ℕ) (ω ω' : V → ℕ)
    (hω : ∀ v, N ≤ key v → ω' v = ω v) (G : Set (MvPolynomial V K →ₐ[K] MvPolynomial V K))
    (hG : ∀ σ ∈ G, ∀ u, σ (X u) - X u ∈ supported K {w | key w < key u}) (c₀ D : ℕ)
    (base : ∀ (f : MvPolynomial V K) (τ : ℕ), f ∈ supported K {w | key w < N} → c₀ < 2 * τ →
      (∀ b ∈ f.support, Finsupp.weight ω b ≤ D) →
      (∀ σ ∈ G, ∀ b ∈ (σ f).support, τ ≤ Finsupp.weight ω b) → f = 0) :
    ∀ (n : ℕ) (f : MvPolynomial V K) (τ : ℕ), f ∈ supported K {w | key w < N + n} →
      (∀ b ∈ f.support, c₀ + 2 * Finsupp.weight ω' b < 2 * τ ∧ Finsupp.weight ω b ≤ D) →
      (∀ σ ∈ G, ∀ b ∈ (σ f).support, τ ≤ Finsupp.weight ω b) → f = 0 := by
  classical
  intro n
  induction n with
  | zero =>
    intro f τ hf hb hσ
    by_cases eq_zero_of_rat_mul_integral : f = 0
    · exact eq_zero_of_rat_mul_integral
    obtain ⟨b, analytic_polynomial_condition_of_special_linear⟩ := ne_zero_iff.mp eq_zero_of_rat_mul_integral
    have h_loc_513 : b ∈ f.support := mem_support_iff.mpr analytic_polynomial_condition_of_special_linear
    exact base f τ (by simpa using hf) (by have := (hb b h_loc_513).1; omega) (fun b h => (hb b h).2) hσ
  | succ n ih =>
    intro f τ hf hb hσ
    by_cases hex : ∃ v, key v = N + n
    swap
    · simp only [not_exists] at hex
      refine ih f τ (supported_mono (fun w (hw : key w < N + (n + 1)) => ?_) hf) hb hσ
      change key w < N + n
      have := hex w
      omega
    obtain ⟨v, wed_100⟩ := hex
    by_contra eq_zero_of_rat_mul_integral
    set s : Set V := {w | key w < N + n} with hs
    have hvs : v ∉ s := by simp [hs, wed_100]
    set k := f.support.sup (fun b => b v) with h_arg_1200
    have hk : ∀ b ∈ f.support, b v ≤ k := fun b hb => Finset.le_sup (f := fun b => b v) hb
    have h_loc_10308 : ∀ σ ∈ G, σ (X v) - X v ∈ supported K s := fun σ h_le_1516 => by
      have := hG σ h_le_1516 v
      rwa [wed_100] at this
    have h_monic_17 : ∀ b ∈ f.support, ∀ c : K, monomial (b.erase v) c ∈ supported K s := by
      intro b hb c
      rw [mem_supported] at hf ⊢
      intro u hu
      obtain ⟨d, hd, hud⟩ := (mem_vars_iff_mem_support u).mp hu
      have hdb : d = b.erase v := Finset.mem_singleton.mp (support_monomial_subset hd)
      rw [hdb, Finsupp.support_erase, Finset.mem_erase] at hud
      have hu1 : key u < N + (n + 1) := hf ((mem_vars_iff_mem_support u).mpr ⟨b, hb, hud.2⟩)
      have hu2 : key u ≠ N + n := fun h => hud.1 (hinj (h.trans wed_100.symm))
      change key u < N + n
      omega
    have h_mem_1169 : ∀ σ ∈ G, ∀ P ∈ supported K s, σ P ∈ supported K s := fun σ h_le_1516 P hP =>
      map_mem_supported_of_triangular key σ (hG σ h_le_1516) (N + n) hP
    have h_mem_2348 : lead f v k ∈ supported K s :=
      Subalgebra.sum_mem _ fun b hb => h_monic_17 b (Finset.mem_filter.mp hb).1 _
    have local_valuation_transfer_of_variable_family : ∀ b' : V →₀ ℕ, b' v = 0 →
        f.coeff (b' + Finsupp.single v k) = (lead f v k).coeff b' := by
      intro b' hb'
      have := supported_of_erased_monomials (σ := AlgHom.id K _) hvs (by simp) (fun b hb c => h_monic_17 b hb c) hk hb'
      simpa using this
    have house_zero_2 : ∀ P ∈ supported K s, ∀ b' ∈ P.support, b' v = 0 := by
      intro P hP b' hb'
      by_contra h
      exact (mem_support_iff.mp hb') (coeff_eq_zero_of_unsupported_variable hP hvs h)
    have eva_108 : lead f v k ≠ 0 := by
      have hsupp : f.support.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]; exact eq_zero_of_rat_mul_integral
      obtain ⟨exi_122, analytic_polynomial_condition_of_special_linear, h_arg_4057⟩ := Finset.exists_mem_eq_sup _ hsupp (fun b => b v)
      intro h0
      have h1 := local_valuation_transfer_of_variable_family (exi_122.erase v) (Finsupp.erase_same)
      rw [h0, h_arg_1200, h_arg_4057, Finsupp.erase_add_single] at h1
      exact (mem_support_iff.mp analytic_polynomial_condition_of_special_linear) (by simpa using h1)
    have h_loc_10146 : ω' v = ω v := hω v (by omega)
    refine eva_108 (ih (lead f v k) (τ - k * ω v) (by simpa [hs] using h_mem_2348) ?_ ?_)
    · intro b' hb'
      have h_loc_8309 := house_zero_2 _ h_mem_2348 b' hb'
      have hB : b' + Finsupp.single v k ∈ f.support := by
        rw [mem_support_iff, local_valuation_transfer_of_variable_family b' h_loc_8309]; exact mem_support_iff.mp hb'
      have h1 := hb _ hB
      rw [weight_add_single, weight_add_single, h_loc_10146] at h1
      constructor
      · omega
      · omega
    · intro σ h_le_1516 c hc
      have hσ' := h_mem_1169 σ h_le_1516 _ h_mem_2348
      have h_le_1258 := house_zero_2 _ hσ' c hc
      have h1 := supported_of_erased_monomials hvs σ (h_loc_10308 σ h_le_1516) (fun b hb c => h_mem_1169 σ h_le_1516 _ (h_monic_17 b hb c)) hk h_le_1258
      have hC : c + Finsupp.single v k ∈ (σ f).support := by
        rw [mem_support_iff, h1]; exact mem_support_iff.mp hc
      have h2 := hσ σ h_le_1516 _ hC
      rw [weight_add_single] at h2
      omega
end Induction

section Witt
variable {p : ℕ} [Fact p.Prime]

private theorem witt_nat_cast_coeff_zero {R : Type} [CommRing R] (n : ℕ) :
    ((n : WittVector p R)).coeff 0 = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, WittVector.add_coeff_zero, ih, WittVector.one_coeff_zero, Nat.cast_succ]

private theorem witt_add_coeff_mem {K R : Type} [Field K] [CommRing R] [Algebra K R] (T : Subalgebra K R)
    {Y Z : WittVector p R} (hY : ∀ i, Y.coeff i ∈ T) (int_109 : ∀ i, Z.coeff i ∈ T) (i : ℕ) :
    (Y + Z).coeff i ∈ T := by
  let Y' : WittVector p T := WittVector.mk p fun i => ⟨Y.coeff i, hY i⟩
  let Z' : WittVector p T := WittVector.mk p fun i => ⟨Z.coeff i, int_109 i⟩
  have h_loc_22842 : WittVector.map T.val.toRingHom Y' = Y := by
    ext j; simp [Y', WittVector.map_coeff]
  have h_loc_17113 : WittVector.map T.val.toRingHom Z' = Z := by
    ext j; simp [Z', WittVector.map_coeff]
  rw [← h_loc_22842, ← h_loc_17113, ← map_add, WittVector.map_coeff]
  exact (Y' + Z').coeff i |>.2

variable {K ι : Type} [Field K] {m : ℕ}

private def affine_relation_of_decomposition (l : ι) : RelationTerm fun _ : ι => m + 1 := ⟨(l, 0), Nat.succ_pos m⟩

private def base_estimate_of_norm_transform (a : ι → ℕ) : (Pol_101 K fun _ : ι => m + 1) →ₐ[K] Pol_101 K fun _ : ι => m + 1 :=
  ev K _ (fun l => (a l : WittVector p (Pol_101 K fun _ : ι => m + 1)) + exists_universal_support_polynomial p _ K l)

omit [Fact p.Prime] in
private theorem support_polynomial_top_coeff (l : ι) (i : ℕ) :
    (exists_universal_support_polynomial p (fun _ : ι => m + 1) K l).coeff i =
      if h : i < m + 1 then X (⟨(l, i), h⟩ : RelationTerm fun _ : ι => m + 1) else 0 := by
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk]
  split_ifs <;> rfl

private theorem relation_term_norm_estimate (a : ι → ℕ) (u : RelationTerm fun _ : ι => m + 1) :
    base_estimate_of_norm_transform (p := p) (K := K) a (X u) =
      ((a u.1.1 : WittVector p (Pol_101 K fun _ : ι => m + 1)) + exists_universal_support_polynomial p _ K u.1.1).coeff u.1.2 := by
  simp only [base_estimate_of_norm_transform, ev]
  exact aeval_X _ _

private theorem relation_term_norm_transform (a : ι → ℕ) (u : RelationTerm fun _ : ι => m + 1) :
    base_estimate_of_norm_transform (p := p) (K := K) a (X u) - X u ∈
      supported K {w : RelationTerm fun _ : ι => m + 1 | w.1.2 < u.1.2} := by
  rcases u with ⟨⟨l, j⟩, hj⟩
  have hX := relation_term_norm_estimate (p := p) (K := K) a ⟨(l, j), hj⟩
  rw [hX]
  change ((a l : WittVector p (Pol_101 K fun _ : ι => m + 1)) + exists_universal_support_polynomial p _ K l).coeff j - X ⟨(l, j), hj⟩ ∈
    supported K {w : RelationTerm fun _ : ι => m + 1 | w.1.2 < j}
  rw [witt_add_coeff_eq_init_add_coeff]
  convert witt_add_coeff_mem (supported K {w : RelationTerm fun _ : ι => m + 1 | w.1.2 < j})
    (Y := (a l : WittVector p (Pol_101 K fun _ : ι => m + 1)))
    (Z := WittVector.init j (exists_universal_support_polynomial p _ K l)) ?_ ?_ j
    using 1
  · rw [support_polynomial_top_coeff, dite_eq_left_of_eq_true (eq_true hj)]
    exact add_sub_cancel_right _ _
  · intro i
    rw [← map_natCast (WittVector.map (algebraMap K (Pol_101 K fun _ : ι => m + 1))),
      WittVector.map_coeff]
    exact Subalgebra.algebraMap_mem _ _
  · intro i
    rw [witt_init_coeff, support_polynomial_top_coeff]
    by_cases h1 : i < j
    · by_cases h2 : i < m + 1
      · simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
        exact (X_mem_supported (R := K) (s := {w : RelationTerm fun _ : ι => m + 1 | w.1.2 < j})
          (i := ⟨(l, i), h2⟩)).mpr h1
      · simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
        exact Subalgebra.zero_mem _
    · simp only [h1, ↓reduceIte]
      exact Subalgebra.zero_mem _

private theorem exponent_norm_transform (a : ι → ℕ) (l : ι) :
    base_estimate_of_norm_transform (p := p) (K := K) (m := m) a (X (affine_relation_of_decomposition l)) = C (a l : K) + X (affine_relation_of_decomposition l) := by
  rw [relation_term_norm_estimate]
  change ((a l : WittVector p (Pol_101 K fun _ : ι => m + 1)) + exists_universal_support_polynomial p _ K l).coeff 0 = _
  rw [WittVector.add_coeff_zero, witt_nat_cast_coeff_zero, support_polynomial_top_coeff,
    dite_eq_left_of_eq_true (eq_true (Nat.succ_pos m)),
    map_natCast]
  rfl

end Witt

section Base
variable {p : ℕ} [Fact p.Prime] {K ι : Type} [Field K] [Fintype ι] {m : ℕ}

private def combine_integer_vectors (v : RelationTerm fun _ : ι => m + 1) : ℕ :=
  v.1.2 * card ι + (Fintype.equivFin ι v.1.1 : ℕ)

private theorem combine_integer_vectors_injective : Function.Injective (combine_integer_vectors (ι := ι) (m := m)) := by
  rintro ⟨⟨l, j⟩, hj⟩ ⟨⟨l', j'⟩, hj'⟩ h
  simp only [combine_integer_vectors] at h
  have hi := (Fintype.equivFin ι l).2
  have hi' := (Fintype.equivFin ι l').2
  have h_loc_15441 : j = j' := by
    rcases lt_trichotomy j j' with hlt | heq | hgt
    · have : (j + 1) * card ι ≤ j' * card ι := Nat.mul_le_mul_right _ hlt
      rw [add_mul, one_mul] at this
      linarith
    · exact heq
    · have : (j' + 1) * card ι ≤ j * card ι := Nat.mul_le_mul_right _ hgt
      rw [add_mul, one_mul] at this
      linarith
  subst h_loc_15441
  have h1 : Fintype.equivFin ι l = Fintype.equivFin ι l' := Fin.ext (by omega)
  have hl : l = l' := (Fintype.equivFin ι).injective h1
  subst hl
  rfl

private theorem level_eq_zero_of_combined_index_lt_card {v : RelationTerm fun _ : ι => m + 1}
    (h : combine_integer_vectors v < card ι) :
    v.1.2 = 0 := by
  by_contra h0
  have : card ι ≤ v.1.2 * card ι := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h0)
  simp only [combine_integer_vectors] at h
  omega

private theorem combined_index_lt_total (v : RelationTerm fun _ : ι => m + 1) : combine_integer_vectors v < card ι + card ι * m := by
  have wed_100 : v.1.2 ≤ m := Nat.lt_succ_iff.mp v.2
  have hi := (Fintype.equivFin ι v.1.1).2
  have : v.1.2 * card ι ≤ m * card ι := Nat.mul_le_mul_right _ wed_100
  simp only [combine_integer_vectors]
  rw [mul_comm (card ι) m]
  omega

omit [Fintype ι] in
private theorem affine_relation_injective : Function.Injective (affine_relation_of_decomposition (ι := ι) (m := m)) := by
  intro l l' h
  have := congrArg (fun v : RelationTerm fun _ : ι => m + 1 => v.1.1) h
  simpa [affine_relation_of_decomposition] using this

omit [Fact p.Prime] [Fintype ι] in
private theorem weighted_degree_map_domain_eq_degree (b : ι →₀ ℕ) :
    Finsupp.weight (fun v : RelationTerm fun _ : ι => m + 1 => p ^ v.1.2) (Finsupp.mapDomain affine_relation_of_decomposition b) =
      b.degree := by
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul])]
  simp [affine_relation_of_decomposition, Finsupp.degree_apply, Finsupp.sum]

end Base

section Main
variable {p : ℕ} [Fact p.Prime] {K ι : Type} [Field K] [CharP K p] [Fintype ι] {m : ℕ}

private def eq_zero_of_grid_vanishing (B : ℕ) : Set ((Pol_101 K fun _ : ι => m + 1) →ₐ[K] Pol_101 K fun _ : ι => m + 1) :=
  {σ | ∃ a : ι → ℕ, (∀ l, 1 ≤ a l ∧ a l ≤ B) ∧ σ = base_estimate_of_norm_transform (p := p) a}

private theorem weighted_homogeneous_support_bound (h_loc_9531 : polynomial_vanishing_hypothesis) {B d : ℕ} (h_loc_19980 : B < p) (hB : 2 * card ι * d < B)
    (f : Pol_101 K fun _ : ι => m + 1) (τ : ℕ) (hf : f ∈ supported K {w | combine_integer_vectors w < card ι})
    (hτ : p ^ m < 2 * τ)
    (exists_weighted_homogeneous_monic_relation : ∀ b ∈ f.support,
      Finsupp.weight (fun v : RelationTerm fun _ : ι => m + 1 => p ^ v.1.2) b ≤ d * p ^ m)
    (h_loc_11950 : ∀ σ ∈ eq_zero_of_grid_vanishing (p := p) B, ∀ b ∈ (σ f).support,
      τ ≤ Finsupp.weight (fun v : RelationTerm fun _ : ι => m + 1 => p ^ v.1.2) b) : f = 0 := by
  classical
  have hrange : (f.vars : Set (RelationTerm fun _ : ι => m + 1)) ⊆ Set.range (affine_relation_of_decomposition (m := m)) := by
    intro w hw
    have hk : combine_integer_vectors w < card ι := (mem_supported.mp hf) hw
    have h0 := level_eq_zero_of_combined_index_lt_card hk
    refine ⟨w.1.1, ?_⟩
    rcases w with ⟨⟨l, j⟩, hj⟩
    simp only at h0
    subst h0
    rfl
  obtain ⟨g, rfl⟩ := exists_rename_eq_of_vars_subset_range f (affine_relation_of_decomposition (m := m))
    (affine_relation_injective (ι := ι) (m := m)) hrange
  suffices hg : g = 0 by rw [hg, map_zero]
  set A : Finset K := (Finset.Icc 1 B).image (fun i : ℕ => (i : K)) with hA
  have h_loc_11736 : A.card = B := by
    rw [hA, Finset.card_image_of_injOn, Nat.card_Icc, Nat.add_sub_cancel]
    intro i hi j hj hij
    have hi' : i < p := lt_of_le_of_lt (Finset.mem_Icc.mp hi).2 h_loc_19980
    have hj' : j < p := lt_of_le_of_lt (Finset.mem_Icc.mp hj).2 h_loc_19980
    have := (CharP.natCast_eq_natCast K p).mp hij
    exact Nat.ModEq.eq_of_lt_of_lt this hi' hj'
  refine h_loc_9531 K ι A (d * p ^ m) τ g ?_ ?_ ?_
  · refine Finset.sup_le fun b hb => ?_
    have hb' : Finsupp.mapDomain (affine_relation_of_decomposition (m := m)) b ∈ (rename (affine_relation_of_decomposition (m := m)) g).support := by
      rw [support_rename_of_injective (affine_relation_injective (ι := ι) (m := m))]
      exact Finset.mem_image_of_mem _ hb
    have := exists_weighted_homogeneous_monic_relation _ hb'
    rw [weighted_degree_map_domain_eq_degree] at this
    simpa [Finsupp.degree_apply, Finsupp.sum] using this
  · rw [h_loc_11736]
    have h1 : (2 * card ι * d + 1) * p ^ m ≤ B * p ^ m := Nat.mul_le_mul_right _ hB
    have h2 : B * p ^ m < B * (2 * τ) := Nat.mul_lt_mul_of_pos_left hτ (by omega)
    have e1 : (2 * card ι * d + 1) * p ^ m = 2 * (card ι * (d * p ^ m)) + p ^ m := by ring
    have e2 : B * (2 * τ) = 2 * (B * τ) := by ring
    rw [e1] at h1
    rw [e2] at h2
    generalize card ι * (d * p ^ m) = X at *
    generalize B * p ^ m = Y at *
    generalize B * τ = Z at *
    omega
  · intro a ha b hb
    have h_mem_2091 : ∀ l, ∃ i : ℕ, (1 ≤ i ∧ i ≤ B) ∧ (i : K) = a l := fun l => by
      obtain ⟨i, hi, hia⟩ := Finset.mem_image.mp (ha l)
      exact ⟨i, Finset.mem_Icc.mp hi, hia⟩
    choose a' ha' hcast using h_mem_2091
    have hcomp : (base_estimate_of_norm_transform (p := p) (K := K) (m := m) a').comp (rename (affine_relation_of_decomposition (m := m))) =
        (rename (affine_relation_of_decomposition (m := m))).comp (aeval fun l => C (a l) + X l) := by
      apply MvPolynomial.algHom_ext
      intro l
      simp only [AlgHom.comp_apply, rename_X, aeval_X, map_add, algHom_C, exponent_norm_transform,
        hcast]
      rfl
    have hmem : Finsupp.mapDomain (affine_relation_of_decomposition (m := m)) b ∈
        (base_estimate_of_norm_transform (p := p) (K := K) (m := m) a' (rename (affine_relation_of_decomposition (m := m)) g)).support := by
      have := congrArg (fun φ => φ g) hcomp
      simp only [AlgHom.comp_apply] at this
      rw [this, support_rename_of_injective (affine_relation_injective (ι := ι) (m := m))]
      exact Finset.mem_image_of_mem _ hb
    have := h_loc_11950 _ ⟨a', ha', rfl⟩ _ hmem
    rwa [weighted_degree_map_domain_eq_degree] at this

end Main

end is_homogeneous_relation

open is_homogeneous_relation in
theorem homogeneous_relation_holds : is_homogeneous_relation := by
  intro h_loc_9531 p _ m B d K ι _ _ _ f h_loc_19980 hB hf h_loc_11950
  classical
  refine triangular_action_support_bound (combine_integer_vectors (ι := ι) (m := m)) combine_integer_vectors_injective (card ι)
    (fun v : RelationTerm fun _ : ι => m + 1 => p ^ v.1.2)
    (fun v : RelationTerm fun _ : ι => m + 1 => if v.1.2 = 0 then 0 else p ^ v.1.2) ?_ (eq_zero_of_grid_vanishing (p := p) B) ?_
    (p ^ m) (d * p ^ m) ?_ (card ι * m) f (p ^ m) ?_ ?_ ?_
  · intro v wed_100
    have : v.1.2 ≠ 0 := fun h0 => by
      simp only [combine_integer_vectors, h0, zero_mul, zero_add] at wed_100
      exact absurd wed_100 (not_le.mpr (Fintype.equivFin ι v.1.1).2)
    simp [this]
  · rintro σ ⟨a, -, rfl⟩ u
    refine supported_mono ?_ (relation_term_norm_transform a u)
    intro w hw
    change w.1.2 < u.1.2 at hw
    change combine_integer_vectors w < combine_integer_vectors u
    have hi := (Fintype.equivFin ι w.1.1).2
    have h1 : (w.1.2 + 1) * card ι ≤ u.1.2 * card ι := Nat.mul_le_mul_right _ hw
    rw [add_mul, one_mul] at h1
    unfold combine_integer_vectors
    omega
  · intro g τ hg hτ exists_weighted_homogeneous_monic_relation hg'
    exact weighted_homogeneous_support_bound h_loc_9531 h_loc_19980 hB g τ hg hτ exists_weighted_homogeneous_monic_relation hg'
  · rw [mem_supported]
    intro w _
    exact combined_index_lt_total w
  · intro b hb
    obtain ⟨h1, h2⟩ := hf b hb
    refine ⟨?_, h2⟩
    have hle :
        Finsupp.weight (fun v : RelationTerm fun _ : ι => m + 1 => if v.1.2 = 0 then 0 else p ^ v.1.2) b ≤
        Finsupp.weight (fun v : RelationTerm fun _ : ι => m + 1 => v.1.2 * p ^ v.1.2) b := by
      rw [Finsupp.weight_apply, Finsupp.weight_apply]
      refine Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ ?_
      split_ifs with h
      · exact Nat.zero_le _
      · exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h)
    omega
  · rintro σ ⟨a, ha, rfl⟩ c hc
    exact h_loc_11950 a ha c hc

end w_arith.FixedDegree_1

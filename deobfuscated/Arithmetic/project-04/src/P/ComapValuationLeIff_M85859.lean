import Mathlib
import P.PointNeZeroOfHomogeneousRelations_M83732
import P.ExistsSpanningFieldGenerators_M03006

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuedFieldExtensions_6
open MvPolynomial IntermediateField Filter E291425
noncomputable section

section exists_spanning_field_generators
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem exists_power_projection [IsAlgClosed k] [CharZero k] {ι : Type} [Fintype ι] (a : ι → Ω) (ha : a ≠ 0)
    [FiniteDimensional (adjoin k (exists_intermediate_field_with_indep_generators a)) Ω] :
    ∃ r : ℕ, 0 < r ∧ ∃ (n M : ℕ) (q : Fin n ⊕ Fin M → Ω), 0 < n ∧
      (∀ s, s ∈ Submodule.span k (Set.range q) ↔ s ∈ bounded_field_elements_2 k a r) ∧ adjoin k (exists_intermediate_field_with_indep_generators q) = ⊤ ∧
      (∀ (m : ℕ) (P : MvPolynomial (Fin n) k), P.IsHomogeneous m → aeval (q ∘ Sum.inl) P = 0 → P = 0) ∧
      (∀ O : ValuationSubring Ω, Over k O → sup_coordinate_valuation O (q ∘ Sum.inl) = sup_coordinate_valuation O q) ∧
      ∀ (j : ℕ) (s : Ω), s ∈ bounded_field_elements_2 k a (r * j) →
        ∃ P : MvPolynomial (Fin n ⊕ Fin M) k, P.IsHomogeneous j ∧ aeval q P = s :=
  ValuedFieldExtensions_6.lie_subspace_compatible.exists_spanning_field_generators a ha

theorem comap_valuation_le_iff_4 (f : Ω →+* Ω) (O : ValuationSubring Ω) (a b : Ω) :
    (O.comap f).valuation a ≤ (O.comap f).valuation b ↔ O.valuation (f a) ≤ O.valuation (f b) := by
  by_cases hb : b = 0
  · subst hb
    simp only [map_zero, le_zero_iff, Valuation.zero_iff]
    exact (map_eq_zero f).symm
  · have hfb : f b ≠ 0 := (map_ne_zero f).2 hb
    have h1 : ∀ (A : ValuationSubring Ω) (x y : Ω), y ≠ 0 →
        (A.valuation x ≤ A.valuation y ↔ x / y ∈ A) := by
      intro A x y hy
      rw [← ValuationSubring.valuation_le_one_iff, Valuation.map_div]
      have eva_108 : A.valuation y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
      have hpos : 0 < A.valuation y := by
        first
          | exact zero_lt_iff.2 eva_108
          | exact pos_iff_ne_zero.2 eva_108
          | exact lt_of_le_of_ne zero_le' (Ne.symm eva_108)
      exact (div_le_one₀ hpos).symm
    rw [h1 _ a b hb, h1 O (f a) (f b) hfb, ValuationSubring.mem_comap, map_div₀]

theorem over_comap_alg_hom (φ : Ω →ₐ[k] Ω) (O : ValuationSubring Ω) (hO : Over k O) :
    Over k (O.comap (φ : Ω →+* Ω)) := by
  intro c
  rw [ValuationSubring.mem_comap]
  show φ (algebraMap k Ω c) ∈ O
  rw [φ.commutes]
  exact hO c

theorem exists_common_sup_coordinate {ι : Type} [Fintype ι] (f : Ω →+* Ω) (O : ValuationSubring Ω) (x : ι → Ω) :
    ∃ e : Ω, (O.comap f).valuation e = sup_coordinate_valuation (O.comap f) x ∧ O.valuation (f e) = sup_coordinate_valuation O (f ∘ x) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨0, ?_, ?_⟩
    · show _ = Finset.univ.sup _
      rw [Finset.univ_eq_empty, Finset.sup_empty, map_zero]
      exact le_antisymm zero_le' bot_le
    · show _ = Finset.univ.sup _
      rw [Finset.univ_eq_empty, Finset.sup_empty, map_zero, map_zero]
      exact le_antisymm zero_le' bot_le
  · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset ι) Finset.univ_nonempty
        (fun i => (O.comap f).valuation (x i))
    refine ⟨x j, hj.symm, ?_⟩
    apply le_antisymm
    · exact Finset.le_sup (f := fun i => O.valuation ((f ∘ x) i)) (Finset.mem_univ j)
    · apply Finset.sup_le
      intro i _
      have hle : (O.comap f).valuation (x i) ≤ (O.comap f).valuation (x j) := by
        rw [← hj]
        exact Finset.le_sup (f := fun i => (O.comap f).valuation (x i)) (Finset.mem_univ i)
      exact (comap_valuation_le_iff_4 f O _ _).1 hle

theorem valuation_map_le_of_comap {ι : Type} [Fintype ι] (f : Ω →+* Ω) (O : ValuationSubring Ω) (a : ι → Ω) (r : ℕ) (x : Ω)
    (hx : (O.comap f).valuation x ≤ sup_coordinate_valuation (O.comap f) a ^ r) : O.valuation (f x) ≤ sup_coordinate_valuation O (f ∘ a) ^ r := by
  obtain ⟨e, he, lie_bracket_eq_zero_of_ne⟩ := exists_common_sup_coordinate f O a
  rw [← he, ← map_pow (O.comap f).valuation] at hx
  rw [← lie_bracket_eq_zero_of_ne, ← map_pow O.valuation, ← map_pow f]
  exact (comap_valuation_le_iff_4 f O _ _).1 hx

theorem sup_valuation_map_eq_of_comap {ι σ : Type} [Fintype ι] [Fintype σ] (f : Ω →+* Ω) (O : ValuationSubring Ω) (a : ι → Ω)
    (q : σ → Ω) (r : ℕ) (h : sup_coordinate_valuation (O.comap f) q = sup_coordinate_valuation (O.comap f) a ^ r) :
    sup_coordinate_valuation O (f ∘ q) = sup_coordinate_valuation O (f ∘ a) ^ r := by
  obtain ⟨e, he, lie_bracket_eq_zero_of_ne⟩ := exists_common_sup_coordinate f O a
  obtain ⟨e2, intertwine_transformed_operator, h_loc_21604⟩ := exists_common_sup_coordinate f O q
  rw [← he, ← intertwine_transformed_operator, ← map_pow (O.comap f).valuation] at h
  rw [← lie_bracket_eq_zero_of_ne, ← h_loc_21604, ← map_pow O.valuation, ← map_pow f]
  exact le_antisymm ((comap_valuation_le_iff_4 f O _ _).1 h.le) ((comap_valuation_le_iff_4 f O _ _).1 h.ge)

theorem sup_coordinate_valuation_mul {σ : Type} [Fintype σ] (O : ValuationSubring Ω) (x : σ → Ω) (c : Ω) :
    sup_coordinate_valuation O (fun i => x i * c) = sup_coordinate_valuation O x * O.valuation c := by
  unfold sup_coordinate_valuation
  simp only [Valuation.map_mul]
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · rw [Finset.univ_eq_empty, Finset.sup_empty, Finset.sup_empty]
    have hb : (⊥ : O.ValueGroup) = 0 := le_antisymm bot_le zero_le'
    rw [hb, zero_mul]
  · apply le_antisymm
    · apply Finset.sup_le
      intro i _
      have hle := Finset.le_sup (f := fun i => O.valuation (x i)) (Finset.mem_univ i)
      first
        | exact mul_le_mul' hle (le_refl _)
        | exact mul_le_mul_of_nonneg_right hle zero_le'
        | exact mul_le_mul_right hle _
    · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset σ) Finset.univ_nonempty
        (fun i => O.valuation (x i))
      rw [hj]
      exact Finset.le_sup (f := fun i => O.valuation (x i) * O.valuation c) (Finset.mem_univ j)

theorem projection_valuation_bound {ι σ : Type} [Fintype ι] [Fintype σ] (φ : Ω →ₐ[k] Ω) {a : ι → Ω} {g : Ω} (hg : g ≠ 0) {d r : ℕ}
    {q : σ → Ω} (h : ∀ O : ValuationSubring Ω, Over k O → sup_coordinate_valuation O (φ ∘ a) = sup_coordinate_valuation O a ^ d * O.valuation g)
    (hq : ∀ s, s ∈ Submodule.span k (Set.range q) ↔ s ∈ bounded_field_elements_2 k a r) (i : σ) :
    φ (q i) * (g ^ r)⁻¹ ∈ bounded_field_elements_2 k a (r * d) := by
  intro O hO
  have h_loc_12522 := over_comap_alg_hom φ O hO
  have h_mem_1918 : q i ∈ bounded_field_elements_2 k a r := (hq (q i)).1 (Submodule.subset_span ⟨i, rfl⟩)
  have h1 : O.valuation (φ (q i)) ≤ sup_coordinate_valuation O (φ ∘ a) ^ r :=
    valuation_map_le_of_comap (φ : Ω →+* Ω) O a r (q i) (h_mem_1918 _ h_loc_12522)
  rw [h O hO] at h1
  have hg0 : O.valuation g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  calc O.valuation (φ (q i) * (g ^ r)⁻¹) = O.valuation (φ (q i)) * (O.valuation g ^ r)⁻¹ := by
        rw [Valuation.map_mul, map_inv₀, map_pow]
    _ ≤ (sup_coordinate_valuation O a ^ d * O.valuation g) ^ r * (O.valuation g ^ r)⁻¹ := by
        first
          | exact mul_le_mul' h1 (le_refl _)
          | exact mul_le_mul_of_nonneg_right h1 zero_le'
          | exact mul_le_mul_right h1 _
    _ = sup_coordinate_valuation O a ^ (r * d) := by
        rw [mul_pow, ← pow_mul, mul_assoc, mul_inv_cancel₀ (pow_ne_zero r hg0), mul_one, mul_comm d r]

theorem projection_valuation_eq {ι σ : Type} [Fintype ι] [Fintype σ] (φ : Ω →ₐ[k] Ω) {a : ι → Ω} {g : Ω} (hg : g ≠ 0) {d r : ℕ}
    {q : σ → Ω} (h : ∀ O : ValuationSubring Ω, Over k O → sup_coordinate_valuation O (φ ∘ a) = sup_coordinate_valuation O a ^ d * O.valuation g)
    (hq : ∀ s, s ∈ Submodule.span k (Set.range q) ↔ s ∈ bounded_field_elements_2 k a r) (O : ValuationSubring Ω) (hO : Over k O) :
    sup_coordinate_valuation O (fun i => φ (q i) * (g ^ r)⁻¹) = sup_coordinate_valuation O q ^ d := by
  have h_loc_12522 := over_comap_alg_hom φ O hO
  have hv' : sup_coordinate_valuation (O.comap (φ : Ω →+* Ω)) q = sup_coordinate_valuation (O.comap (φ : Ω →+* Ω)) a ^ r := sup_coordinate_valuation_eq_pow hq _ h_loc_12522
  have hφ : sup_coordinate_valuation O (φ ∘ q) = sup_coordinate_valuation O (φ ∘ a) ^ r := sup_valuation_map_eq_of_comap (φ : Ω →+* Ω) O a q r hv'
  have wed_100 : sup_coordinate_valuation O q = sup_coordinate_valuation O a ^ r := sup_coordinate_valuation_eq_pow hq O hO
  have hg0 : O.valuation g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have hmul : sup_coordinate_valuation O (fun i => φ (q i) * (g ^ r)⁻¹) = sup_coordinate_valuation O (φ ∘ q) * O.valuation ((g ^ r)⁻¹) :=
    sup_coordinate_valuation_mul O (φ ∘ q) _
  rw [hmul, hφ, h O hO, wed_100, map_inv₀, map_pow, mul_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero r hg0), mul_one,
    ← pow_mul, ← pow_mul, mul_comm d r]

theorem frame_valuation_criterion [IsAlgClosed k] [CharZero k] {ι : Type} [Fintype ι] (φ : Ω →ₐ[k] Ω) (a : ι → Ω) (ha : a ≠ 0)
    (g : Ω) (hg : g ≠ 0) (d : ℕ) (hd : 2 ≤ d) [FiniteDimensional (adjoin k (exists_intermediate_field_with_indep_generators a)) Ω]
    (h : ∀ O : ValuationSubring Ω, Over k O → sup_coordinate_valuation O (φ ∘ a) = sup_coordinate_valuation O a ^ d * O.valuation g) :
    ∃ (T : DerivationEmbeddingInvariance k) (q : T.ι → Ω) (r : ℕ), T.d = d ∧ 0 < r ∧ adjoin k (exists_intermediate_field_with_indep_generators q) = ⊤ ∧
      (∀ (m : ℕ) (P : T.R), P.IsHomogeneous m → (P ∈ T.I ↔ aeval q P = 0)) ∧ φ ∘ q = g ^ r • T.cont_diff_at_complex_linear_apply q ∧
      ∀ s : Ω, s ∈ Submodule.span k (Set.range q) ↔
        ∀ O : ValuationSubring Ω, Over k O → O.valuation s ≤ sup_coordinate_valuation O a ^ r := by
  obtain ⟨r, hr, n, M, q, hn, hq, htop, hind, hint, hgen⟩ := exists_power_projection (k := k) a ha
  have wed_100 : ∀ O : ValuationSubring Ω, Over k O → sup_coordinate_valuation O q = sup_coordinate_valuation O a ^ r := fun O hO => sup_coordinate_valuation_eq_pow hq O hO
  have hF : ∀ i, ∃ P : MvPolynomial (Fin n ⊕ Fin M) k, P.IsHomogeneous d ∧ aeval q P = φ (q i) * (g ^ r)⁻¹ :=
    fun i => hgen d _ (projection_valuation_bound φ hg h hq i)
  choose F h_diff_80 h_mem_542 using hF
  have hnorm : ∀ (j : ℕ) (s : Ω), (∀ O : ValuationSubring Ω, Over k O → O.valuation s ≤ sup_coordinate_valuation O q ^ j) →
      ∃ P : MvPolynomial (Fin n ⊕ Fin M) k, P.IsHomogeneous j ∧ aeval q P = s := by
    intro j s hs
    apply hgen j s
    intro O hO
    have hs' := hs O hO
    rwa [wed_100 O hO, ← pow_mul] at hs'
  have hbase : ∀ O : ValuationSubring Ω, Over k O → sup_coordinate_valuation O (fun i => aeval q (F i)) = sup_coordinate_valuation O q ^ d := by
    intro O hO
    simp only [h_mem_542]
    exact projection_valuation_eq φ hg h hq O hO
  have hmaps : ∀ (m : ℕ) (P : MvPolynomial (Fin n ⊕ Fin M) k), P.IsHomogeneous m → aeval q P = 0 →
      aeval (fun i => aeval q (F i)) P = 0 := by
    intro m P hP h0
    have e : (fun i => aeval q (F i)) = fun i => (g ^ r)⁻¹ * φ (q i) := by
      funext i
      rw [h_mem_542, mul_comm]
    have h_loc_16527 : aeval (fun i => φ (q i)) P = φ (aeval q P) := by
      rw [← MvPolynomial.comp_aeval]
      rfl
    rw [e, aeval_homogeneous_scale_1 hP, h_loc_16527, h0, map_zero, mul_zero]
  refine ⟨homogeneous_projection_data q d hd hn F h_diff_80 hind hint hnorm hbase hmaps, q, r, rfl, hr, htop, ?_, ?_, ?_⟩
  · intro m P hP
    exact homogeneous_mem_vanishing_ideal_iff q hP
  · funext i
    have e : g ^ r * aeval q (F i) = φ (q i) := by
      rw [h_mem_542 i, mul_comm, mul_assoc, inv_mul_cancel₀ (pow_ne_zero r hg), mul_one]
    exact e.symm
  · intro s
    exact hq s

end exists_spanning_field_generators

section exists_independent_iterated_preimage
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

def even_theta_coordinate (S : DerivationEmbeddingInvariance k) (b : ℕ) (i : S.ι) : S.R := (bind₁ S.F)^[b] (X i)


theorem aeval_iterate_bind_1 (S : DerivationEmbeddingInvariance k) (b : ℕ) {Ω' : Type} [Field Ω'] [Algebra k Ω'] (y : S.ι → Ω') (P : S.R) :
    aeval y ((bind₁ S.F)^[b] P) = aeval (S.cont_diff_at_complex_linear_apply^[b] y) P := by
  induction b generalizing y with
  | zero => rfl
  | succ b ih =>
    rw [Function.iterate_succ_apply', aeval_bind₁, Function.iterate_succ_apply]
    exact ih (S.cont_diff_at_complex_linear_apply y)

theorem homogeneous_bind {σ : Type} (F : σ → MvPolynomial σ k) {d m : ℕ} (hF : ∀ i, (F i).IsHomogeneous d)
    (P : MvPolynomial σ k) (hP : P.IsHomogeneous m) : (bind₁ F P).IsHomogeneous (d * m) := by
  have h := hP.eval₂ (algebraMap k (MvPolynomial σ k)) F
    (fun r => by rw [MvPolynomial.algebraMap_eq]; exact isHomogeneous_C σ r) hF
  show (aeval F P).IsHomogeneous (d * m)
  rw [aeval_def]
  exact h

theorem bind_iterated_coordinates (S : DerivationEmbeddingInvariance k) (b : ℕ) (P : S.R) : bind₁ (even_theta_coordinate S b) P = (bind₁ S.F)^[b] P := by
  induction b generalizing P with
  | zero =>
    show bind₁ (fun i => (X i : S.R)) P = P
    rw [bind₁_X_left]
    rfl
  | succ b ih =>
    have e : even_theta_coordinate S (b + 1) = fun i => bind₁ S.F (even_theta_coordinate S b i) := by
      funext i
      exact Function.iterate_succ_apply' _ _ _
    rw [e, ← bind₁_bind₁, ih, ← Function.iterate_succ_apply' (bind₁ S.F) b P]

theorem iterate_bind_mem_ideal (S : DerivationEmbeddingInvariance k) (b : ℕ) (P : S.R) (hP : P ∈ S.I) : (bind₁ S.F)^[b] P ∈ S.I := by
  induction b with
  | zero => exact hP
  | succ b ih =>
    rw [Function.iterate_succ_apply']
    exact S.maps _ ih

theorem coordinate_map_preserves_relations (S : DerivationEmbeddingInvariance k) {Ω' : Type} [Field Ω'] [Algebra k Ω'] (y : S.ι → Ω') (hy : S.I ≤ eval_eq_zero_of_mapped_theta_vanishing k y) :
    S.I ≤ eval_eq_zero_of_mapped_theta_vanishing k (S.cont_diff_at_complex_linear_apply y) := by
  intro P hP
  have h1 : bind₁ S.F P ∈ eval_eq_zero_of_mapped_theta_vanishing k y := hy (S.maps P hP)
  rw [eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker] at h1 ⊢
  rw [aeval_bind₁] at h1
  exact h1

theorem aeval_iterate_coordinates (S : DerivationEmbeddingInvariance k) (b : ℕ) {Ω' : Type} [Field Ω'] [Algebra k Ω'] (y : S.ι → Ω') :
    (fun i => aeval y (even_theta_coordinate S b i)) = S.cont_diff_at_complex_linear_apply^[b] y := by
  funext i
  show aeval y ((bind₁ S.F)^[b] (X i)) = _
  rw [aeval_iterate_bind_1, aeval_X]

theorem iterate_coordinate_homogeneous (S : DerivationEmbeddingInvariance k) (b : ℕ) (i : S.ι) : (even_theta_coordinate S b i).IsHomogeneous (S.d ^ b) := by
  induction b with
  | zero => exact isHomogeneous_X k i
  | succ b ih =>
    show ((bind₁ S.F)^[b + 1] (X i)).IsHomogeneous (S.d ^ (b + 1))
    rw [Function.iterate_succ_apply', pow_succ, mul_comm]
    exact homogeneous_bind S.F S.induced_element_map _ ih

theorem bind_iterated_mem_ideal (S : DerivationEmbeddingInvariance k) (b : ℕ) (P : S.R) (hP : P ∈ S.I) : bind₁ (even_theta_coordinate S b) P ∈ S.I := by
  rw [bind_iterated_coordinates]
  exact iterate_bind_mem_ideal S b P hP

theorem max_sup_iterated_valuation (S : DerivationEmbeddingInvariance k) (b : ℕ) (Ω' : Type) [Field Ω'] [Algebra k Ω'] (y : S.ι → Ω') (O : ValuationSubring Ω')
    (hO : Over k O) (hy : S.I ≤ eval_eq_zero_of_mapped_theta_vanishing k y) :
    max 1 (sup_coordinate_valuation O fun i => aeval y (even_theta_coordinate S b (.inl i))) = max 1 (sup_coordinate_valuation O fun i => y (.inl i)) ^ (S.d ^ b) := by
  have h1 : (fun i => aeval y (even_theta_coordinate S b (.inl i))) = fun i => (S.cont_diff_at_complex_linear_apply^[b] y) (.inl i) := by
    funext i
    exact congrFun (aeval_iterate_coordinates S b y) (.inl i)
  rw [h1]
  clear h1
  induction b generalizing y with
  | zero =>
    rw [pow_zero, pow_one]
    rfl
  | succ b ih =>
    rw [Function.iterate_succ_apply, ih (S.cont_diff_at_complex_linear_apply y) (coordinate_map_preserves_relations S y hy)]
    have hp := S.pole Ω' y O hO hy
    have e : (sup_coordinate_valuation O fun i => S.cont_diff_at_complex_linear_apply y (.inl i)) = sup_coordinate_valuation O fun i => aeval y (S.F (.inl i)) := rfl
    rw [e, hp, ← pow_mul, pow_succ']

def rescale_even_theta_relations (S : DerivationEmbeddingInvariance k) (b : ℕ) (hb : 0 < b) : DerivationEmbeddingInvariance k :=
  { S with
    d := S.d ^ b
    two_le := le_trans S.two_le (Nat.le_self_pow hb.ne' _)
    F := even_theta_coordinate S b
    maps := bind_iterated_mem_ideal S b
    pole := max_sup_iterated_valuation S b
    induced_element_map := iterate_coordinate_homogeneous S b }

theorem iterate_block_eq_iterate_mul (S : DerivationEmbeddingInvariance k) (b : ℕ) (hb : 0 < b) (j : ℕ) {Ω' : Type} [Field Ω'] [Algebra k Ω'] (y : S.ι → Ω') :
    (rescale_even_theta_relations S b hb).cont_diff_at_complex_linear_apply^[j] y = S.cont_diff_at_complex_linear_apply^[b * j] y := by
  have happ : ∀ z : S.ι → Ω', (rescale_even_theta_relations S b hb).cont_diff_at_complex_linear_apply z = S.cont_diff_at_complex_linear_apply^[b] z := fun z => aeval_iterate_coordinates S b z
  induction j generalizing y with
  | zero => rfl
  | succ j ih =>
    show (rescale_even_theta_relations S b hb).cont_diff_at_complex_linear_apply^[j] ((rescale_even_theta_relations S b hb).cont_diff_at_complex_linear_apply y) = _
    rw [ih ((rescale_even_theta_relations S b hb).cont_diff_at_complex_linear_apply y), happ, ← Function.iterate_add_apply, show b * (j + 1) = b * j + b by ring]

def theta_quotient_projection (S : DerivationEmbeddingInvariance k) (b : ℕ) (hb : 0 < b) (Q : Quot (rescale_even_theta_relations S b hb)) : Quot S where
  T := Q.T
  b := b * Q.b
  m := Q.m
  b_pos := Nat.mul_pos hb Q.b_pos
  deg := by rw [Q.deg, pow_mul]; rfl
  dim := Q.dim
  D := Q.D
  prime := Q.prime
  left := Q.left
  right := Q.right
  scale := Q.scale
  trdeg := Q.trdeg
  step := fun Ω' _ _ y q h => by
    rw [← iterate_block_eq_iterate_mul S b hb]
    exact Q.step Ω' y q h
  exists_theta_mem_mul_with_smul_identity := fun Ω' _ _ _ y q hy h => by
    rw [← iterate_block_eq_iterate_mul S b hb] at h
    exact Q.exists_theta_mem_mul_with_smul_identity Ω' y q hy h
  fibre := Q.fibre

end exists_independent_iterated_preimage

end
end ValuedFieldExtensions_6

import P.ExistsRightInverseMinorBound_M05259
import P.ExistsExponentialCountingParameters_M28784

noncomputable section

open MvPolynomial

namespace w_arith.PolynomialLinearAlgebra_1.Cone

private def resize_zero {R : Type} [Zero R] {n : ℕ} (f : Fin n → R) (len : ℕ) (l : Fin len) : R :=
  if h : (l : ℕ) < n then f ⟨l, h⟩ else 0

private def System.four_coordinate_blocks (Q : System) {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (S : ι → Fin Q.r)
    (z : ι → Fin Q.N → R) (n₁ n₂ len : ℕ) : Fin 4 → Fin len → R :=
  ![resize_zero (symm (Q.exists_exponential_counting_parameters z) n₁) len, resize_zero (symm (Q.den z) n₁) len,
    resize_zero (symm (Q.reduction_of_canonical_height_hypotheses S z) n₂) len, resize_zero (symm (Q.lie_word_functional_of_index_bounds S z) n₂) len]

private lemma exists_valuation_subring_comap_eq {L M : Type} [Field L] [Field M] (f : L →+* M)
    (O : ValuationSubring L) : ∃ O' : ValuationSubring M, O'.comap f = O := by
  obtain ⟨A, hA, hloc⟩ := IsLocalRing.exists_factor_valuationRing (f.comp O.subtype)
  refine ⟨A, ValuationSubring.ext _ _ fun x => ⟨fun hfx => ?_, fun hx => hA ⟨x, hx⟩⟩⟩
  rw [ValuationSubring.mem_comap] at hfx
  by_contra hx
  have hx0 : x ≠ 0 := fun h => hx (h ▸ O.zero_mem)
  have hinv : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hx
  have hunit : IsUnit ((f.comp O.subtype).codRestrict A.toSubring hA ⟨x⁻¹, hinv⟩) :=
    isUnit_iff_exists_inv.mpr ⟨⟨f x, hfx⟩, Subtype.ext (by
      simp [inv_mul_cancel₀ ((map_ne_zero f).mpr hx0)])⟩
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp (IsUnit.of_map _ _ hunit)
  have : (u : L) = x := by
    have h := congrArg Subtype.val hu
    simp only [MulMemClass.coe_mul, OneMemClass.coe_one] at h
    field_simp at h
    exact h
  exact hx (this ▸ u.2)

private lemma comap_valuation_le_iff_3 {L M : Type} [Field L] [Field M] (f : L →+* M) (O : ValuationSubring M)
    (a b : L) : (O.comap f).valuation a ≤ (O.comap f).valuation b ↔ O.valuation (f a) ≤ O.valuation (f b) := by
  have key : ∀ {F : Type} [Field F] (A : ValuationSubring F) (a b : F), b ≠ 0 →
      (A.valuation a ≤ A.valuation b ↔ a / b ∈ A) := by
    intro F _ A a b hb
    rw [← A.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hb))]
  by_cases hb : b = 0
  · subst hb
    simp
  · rw [key _ _ _ hb, key _ _ _ ((map_ne_zero f).mpr hb), ValuationSubring.mem_comap, map_div₀]

private lemma exists_uniform_upper_bound_iff {ι κ Γ : Type} [Finite κ] [Nonempty κ] [LinearOrder Γ] (f : ι → Γ) (g : κ → Γ) :
    (∃ j, ∀ i, f i ≤ g j) ↔ ∀ i, ∃ j, f i ≤ g j := by
  refine ⟨fun ⟨j, hj⟩ i => ⟨j, hj i⟩, fun h => ?_⟩
  obtain ⟨j, hj⟩ := Finite.exists_max g
  exact ⟨j, fun i => (h i).elim fun j' h' => h'.trans (hj j')⟩

private lemma valuation_bound_of_card_le (hS : l_series_condition) {M ι κ : Type} [Field M] [Fintype ι] [Fintype κ] [Nonempty ι]
    [Nonempty κ] (O : ValuationSubring M) (a : ι → M) (b : κ → M) (c : M) {n len : ℕ}
    (hι : Fintype.card ι ≤ n) (hκ : Fintype.card κ ≤ n) (hn : n ≤ len) :
    (∀ l, ∃ l', O.valuation (c ^ n.factorial * resize_zero (symm a n) len l) ≤
      O.valuation (resize_zero (symm b n) len l')) ↔ ∀ i, ∃ j, O.valuation (c * a i) ≤ O.valuation (b j) := by
  set v := O.valuation
  have hn₀ : 0 < n := Fintype.card_pos.trans_le hι
  have hfac : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  obtain ⟨hA₁, hA₂⟩ := (hS M ι a n hι).1 O
  obtain ⟨hB₁, hB₂⟩ := (hS M κ b n hκ).1 O
  have h_loc_8010 : ∀ {e : Fin n → M} {k : Fin n}, resize_zero e len ⟨k, k.2.trans_le hn⟩ = e k := by
    intro e k
    simp [resize_zero]
  have ten_101 : ∀ s t : ValuationSubring.ValueGroup O, s ^ n.factorial ≤ t ^ n.factorial ↔ s ≤ t :=
    fun s t => pow_le_pow_iff_left₀ zero_le zero_le hfac
  calc (∀ l, ∃ l', v (c ^ n.factorial * resize_zero (symm a n) len l) ≤ v (resize_zero (symm b n) len l'))
      ↔ ∀ k, ∃ k', v (c ^ n.factorial * symm a n k) ≤ v (symm b n k') := by
        constructor
        · intro H k
          obtain ⟨l', hl'⟩ := H ⟨k, k.2.trans_le hn⟩
          rw [h_loc_8010] at hl'
          by_cases hl : (l' : ℕ) < n
          · exact ⟨⟨l', hl⟩, by simpa [resize_zero, hl] using hl'⟩
          · refine ⟨⟨0, hn₀⟩, hl'.trans ?_⟩
            simp [resize_zero, hl]
        · intro H l
          by_cases hl : (l : ℕ) < n
          · obtain ⟨k', hk'⟩ := H ⟨l, hl⟩
            exact ⟨⟨k', k'.2.trans_le hn⟩, by simpa [resize_zero, hl] using hk'⟩
          · exact ⟨⟨0, hn₀.trans_le hn⟩, by simp [resize_zero, hl]⟩
    _ ↔ ∀ i, ∃ j, v (c * a i) ≤ v (b j) := by
        constructor
        · intro H i
          obtain ⟨k, hk⟩ := hA₁ i
          obtain ⟨k', hk'⟩ := H k
          obtain ⟨j, hj⟩ := hB₂ k'
          refine ⟨j, (ten_101 _ _).mp ?_⟩
          calc v (c * a i) ^ n.factorial = v c ^ n.factorial * v (a i) ^ n.factorial := by rw [map_mul, mul_pow]
            _ ≤ v c ^ n.factorial * v (symm a n k) := by gcongr
            _ = v (c ^ n.factorial * symm a n k) := by rw [map_mul, map_pow]
            _ ≤ v (symm b n k') := hk'
            _ ≤ v (b j) ^ n.factorial := hj
        · intro H k
          obtain ⟨i, hi⟩ := hA₂ k
          obtain ⟨j, hj⟩ := H i
          obtain ⟨k', hk'⟩ := hB₁ j
          refine ⟨k', ?_⟩
          calc v (c ^ n.factorial * symm a n k) = v c ^ n.factorial * v (symm a n k) := by rw [map_mul, map_pow]
            _ ≤ v c ^ n.factorial * v (a i) ^ n.factorial := by gcongr
            _ = v (c * a i) ^ n.factorial := by rw [map_mul, mul_pow]
            _ ≤ v (b j) ^ n.factorial := (ten_101 _ _).mpr hj
            _ ≤ v (symm b n k') := hk'

private lemma exists_resize_symm_ne_zero (hS : l_series_condition) {M ι : Type} [Field M] [Fintype ι] [Nonempty ι]
    (a : ι → M) {n len : ℕ} (hι : Fintype.card ι ≤ n) (hn : n ≤ len) (ha : ∃ i, a i ≠ 0) :
    ∃ l, resize_zero (symm a n) len l ≠ 0 := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨k, hk⟩ := ((hS M ι a n hι).1 ⊤).1 i
  refine ⟨⟨k, k.2.trans_le hn⟩, fun h0 => hi ?_⟩
  simp only [resize_zero, k.2, dite_true, Fin.eta] at h0
  rw [h0, map_zero, le_zero_iff, pow_eq_zero_iff (Nat.factorial_ne_zero n)] at hk
  exact (Valuation.zero_iff _).mp hk

private lemma map_symm_1 {R R' ι : Type} [CommRing R] [CommRing R'] [Fintype ι] (f : R →+* R') (a : ι → R) (n : ℕ)
    (k : Fin n) : f (symm a n k) = symm (f ∘ a) n k := by
  simp only [symm, map_pow, Finset.esymm_map_val, map_sum, map_prod, Function.comp_apply]

private lemma map_aeval_int {R R' σ : Type} [CommRing R] [CommRing R'] (f : R →+* R') (z : σ → R)
    (P : MvPolynomial σ ℤ) : f (aeval z P) = aeval (f ∘ z) P :=
  comp_aeval_apply (f := z) f.toIntAlgHom P

private lemma System.map_counting_parameter (Q : System) {R R' ι : Type} [CommRing R] [CommRing R'] [Fintype ι] (f : R →+* R')
    (z : ι → Fin Q.N → R) (t : ι → Fin Q.N) : f (Q.exists_exponential_counting_parameters z t) = Q.exists_exponential_counting_parameters (fun i => f ∘ z i) t := by
  simp only [System.exists_exponential_counting_parameters, System.indexed_scalar, map_prod, apply_ite f, map_pow, map_zero, Function.comp_apply]

private lemma System.map_denominator (Q : System) {R R' ι : Type} [CommRing R] [CommRing R'] [Fintype ι] [DecidableEq ι]
    (f : R →+* R') (z : ι → Fin Q.N → R) (t : ι × (ι → Fin Q.N)) :
    f (Q.den z t) = Q.den (fun i => f ∘ z i) t := by
  simp only [System.den, System.indexed_scalar, map_prod, apply_ite f, map_pow, map_zero, Function.comp_apply]

private lemma System.map_homogeneous_coordinate (Q : System) {R R' ι : Type} [CommRing R] [CommRing R'] (f : R →+* R')
    (S : ι → Fin Q.r) (z : ι → Fin Q.N → R) (i : ι) (p : Option (Fin Q.N) × Option (Fin Q.q)) :
    f (Q.coordinate_pow_mem_of_homogeneous_system S z i p) = Q.coordinate_pow_mem_of_homogeneous_system S (fun i => f ∘ z i) i p := by
  obtain ⟨p₁, p₂⟩ := p
  cases p₁ <;> cases p₂ <;> simp only [System.coordinate_pow_mem_of_homogeneous_system, Option.elim, map_mul, map_one, map_aeval_int] <;> rfl

private lemma System.map_arithmetic_reduction (Q : System) {R R' ι : Type} [CommRing R] [CommRing R'] [Fintype ι] (f : R →+* R')
    (S : ι → Fin Q.r) (z : ι → Fin Q.N → R) (t : ι → Option (Fin Q.N) × Option (Fin Q.q)) :
    f (Q.reduction_of_canonical_height_hypotheses S z t) = Q.reduction_of_canonical_height_hypotheses S (fun i => f ∘ z i) t := by
  simp only [System.reduction_of_canonical_height_hypotheses, map_prod, Q.map_homogeneous_coordinate]

private lemma System.map_lie_word_functional (Q : System) {R R' ι : Type} [CommRing R] [CommRing R'] [Fintype ι] [DecidableEq ι]
    (f : R →+* R') (S : ι → Fin Q.r) (z : ι → Fin Q.N → R)
    (t : (ι × Fin Q.q) × (ι → Option (Fin Q.N) × Option (Fin Q.q))) :
    f (Q.lie_word_functional_of_index_bounds S z t) = Q.lie_word_functional_of_index_bounds S (fun i => f ∘ z i) t := by
  simp only [System.lie_word_functional_of_index_bounds, map_mul, map_prod, Q.map_homogeneous_coordinate, map_aeval_int]

private lemma map_resize_zero {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {n : ℕ} (g : Fin n → R)
    (len : ℕ) (l : Fin len) : f (resize_zero g len l) = resize_zero (f ∘ g) len l := by
  unfold resize_zero
  split_ifs <;> simp

private lemma System.map_indexed_coefficient (Q : System) {R R' ι : Type} [CommRing R] [CommRing R'] [Fintype ι]
    [DecidableEq ι] (f : R →+* R') (S : ι → Fin Q.r) (z : ι → Fin Q.N → R) (n₁ n₂ len : ℕ) (k : Fin 4) (l : Fin len) :
    f (Q.four_coordinate_blocks S z n₁ n₂ len k l) = Q.four_coordinate_blocks S (fun i => f ∘ z i) n₁ n₂ len k l := by
  have hnum : f ∘ Q.exists_exponential_counting_parameters z = Q.exists_exponential_counting_parameters (fun i => f ∘ z i) := funext (Q.map_counting_parameter f z)
  have hden : f ∘ Q.den z = Q.den (fun i => f ∘ z i) := funext (Q.map_denominator f z)
  have h_loc_9509 : f ∘ Q.reduction_of_canonical_height_hypotheses S z = Q.reduction_of_canonical_height_hypotheses S (fun i => f ∘ z i) := funext (Q.map_arithmetic_reduction f S z)
  have hlo_168 : f ∘ Q.lie_word_functional_of_index_bounds S z = Q.lie_word_functional_of_index_bounds S (fun i => f ∘ z i) := funext (Q.map_lie_word_functional f S z)
  fin_cases k <;>
    simp only [System.four_coordinate_blocks, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, map_resize_zero] <;>
    congr 1 <;> funext m <;> simp only [Function.comp_apply, map_symm_1, hnum, hden, h_loc_9509, hlo_168]

private lemma System.exists_equiv_filtered_indices (hL : valued_multivariate_condition) (Q : System) {K L : Type} [Field K] [Field L]
    [Algebra K L] (x : Fin Q.N → K) (σ : L ≃ₐ[K] L) :
    ∃ e : Q.filtered_piece_le_homogeneous_image (algebraMap K L ∘ x) ≃ Q.filtered_piece_le_homogeneous_image (algebraMap K L ∘ x), ∀ i, (e i).1 = (i.1.1, σ ∘ i.1.2) := by
  have hmem : ∀ τ : L ≃ₐ[K] L, ∀ i : Q.filtered_piece_le_homogeneous_image (algebraMap K L ∘ x),
      (i.1.1, τ ∘ i.1.2) ∈ Q.filtered_piece_le_homogeneous_image (algebraMap K L ∘ x) := by
    intro τ i
    have h := (hL Q L L (τ : L →+* L) (algebraMap K L ∘ x)).2.1 i.1 i.2
    have hx : (τ : L →+* L) ∘ (algebraMap K L ∘ x) = algebraMap K L ∘ x := funext fun p => τ.commutes (x p)
    rw [hx] at h
    exact h
  refine ⟨⟨fun i => ⟨_, hmem σ i⟩, fun i => ⟨_, hmem σ.symm i⟩, fun i => ?_, fun i => ?_⟩, fun i => rfl⟩ <;>
    exact Subtype.ext (Prod.ext rfl (funext fun p => by simp))

private lemma System.counting_parameters_reindex (Q : System) {R ι : Type} [CommRing R] [Fintype ι] (z : ι → Fin Q.N → R)
    (e : ι ≃ ι) (t : ι → Fin Q.N) : Q.exists_exponential_counting_parameters (z ∘ e) t = Q.exists_exponential_counting_parameters z (t ∘ e.symm) :=
  Fintype.prod_equiv e _ _ fun i => by simp [System.indexed_scalar]

private lemma System.den_reindex (Q : System) {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
    (z : ι → Fin Q.N → R) (e : ι ≃ ι) (t : ι × (ι → Fin Q.N)) :
    Q.den (z ∘ e) t = Q.den z (e t.1, t.2 ∘ e.symm) :=
  Finset.prod_equiv e (fun i => by simp [e.injective.ne_iff]) fun i _ => by simp [System.indexed_scalar]

private lemma System.homogeneous_coordinate_reindex (Q : System) {R ι : Type} [CommRing R] (S : ι → Fin Q.r)
    (z : ι → Fin Q.N → R) (e : ι ≃ ι) (hS : ∀ i, S (e i) = S i) (i : ι)
    (p : Option (Fin Q.N) × Option (Fin Q.q)) : Q.coordinate_pow_mem_of_homogeneous_system S (z ∘ e) i p = Q.coordinate_pow_mem_of_homogeneous_system S z (e i) p := by
  simp [System.coordinate_pow_mem_of_homogeneous_system, hS]

private lemma System.reduction_reindex (Q : System) {R ι : Type} [CommRing R] [Fintype ι] (S : ι → Fin Q.r)
    (z : ι → Fin Q.N → R) (e : ι ≃ ι) (hS : ∀ i, S (e i) = S i) (t : ι → Option (Fin Q.N) × Option (Fin Q.q)) :
    Q.reduction_of_canonical_height_hypotheses S (z ∘ e) t = Q.reduction_of_canonical_height_hypotheses S z (t ∘ e.symm) :=
  Fintype.prod_equiv e _ _ fun i => by simp [Q.homogeneous_coordinate_reindex S z e hS]

private lemma System.lie_functional_reindex (Q : System) {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
    (S : ι → Fin Q.r) (z : ι → Fin Q.N → R) (e : ι ≃ ι) (hS : ∀ i, S (e i) = S i)
    (t : (ι × Fin Q.q) × (ι → Option (Fin Q.N) × Option (Fin Q.q))) :
    Q.lie_word_functional_of_index_bounds S (z ∘ e) t = Q.lie_word_functional_of_index_bounds S z ((e t.1.1, t.1.2), t.2 ∘ e.symm) := by
  unfold System.lie_word_functional_of_index_bounds
  congr 1
  · simp [hS]
  · exact Finset.prod_equiv e (fun i => by simp [e.injective.ne_iff]) fun i _ => by
      simp [Q.homogeneous_coordinate_reindex S z e hS]

private lemma System.filtered_image_base_change (hS : l_series_condition) (hL : valued_multivariate_condition) (Q : System) {K L : Type} [Field K]
    [Field L] [Algebra K L] [IsGalois K L] (x : Fin Q.N → K) [Fintype (Q.filtered_piece_le_homogeneous_image (algebraMap K L ∘ x))]
    [DecidableEq (Q.filtered_piece_le_homogeneous_image (algebraMap K L ∘ x))] [Nonempty (Q.filtered_piece_le_homogeneous_image (algebraMap K L ∘ x))] [Nonempty (Fin Q.N)]
    [Nonempty (Fin Q.q)] {n₁ n₂ len : ℕ}
    (h₁ : Fintype.card (Q.filtered_piece_le_homogeneous_image (algebraMap K L ∘ x) × (Q.filtered_piece_le_homogeneous_image (algebraMap K L ∘ x) → Fin Q.N)) ≤ n₁)
    (h₁' : Fintype.card (Q.filtered_piece_le_homogeneous_image (algebraMap K L ∘ x) → Fin Q.N) ≤ n₁)
    (h₂ : Fintype.card ((Q.filtered_piece_le_homogeneous_image (algebraMap K L ∘ x) × Fin Q.q) ×
      (Q.filtered_piece_le_homogeneous_image (algebraMap K L ∘ x) → Option (Fin Q.N) × Option (Fin Q.q))) ≤ n₂)
    (h₂' : Fintype.card (Q.filtered_piece_le_homogeneous_image (algebraMap K L ∘ x) → Option (Fin Q.N) × Option (Fin Q.q)) ≤ n₂)
    (k : Fin 4) (l : Fin len) :
    Q.four_coordinate_blocks (fun i : Q.filtered_piece_le_homogeneous_image (algebraMap K L ∘ x) => i.1.1) (fun i => i.1.2) n₁ n₂ len k l ∈
      (algebraMap K L).range := by
  set S : Q.filtered_piece_le_homogeneous_image (algebraMap K L ∘ x) → Fin Q.r := fun i => i.1.1
  set z : Q.filtered_piece_le_homogeneous_image (algebraMap K L ∘ x) → Fin Q.N → L := fun i => i.1.2
  have key : ∀ σ : L ≃ₐ[K] L, ∃ e : Q.filtered_piece_le_homogeneous_image (algebraMap K L ∘ x) ≃ Q.filtered_piece_le_homogeneous_image (algebraMap K L ∘ x),
      (∀ i, S (e i) = S i) ∧ (fun i => (σ : L →+* L) ∘ z i) = z ∘ e := by
    intro σ
    obtain ⟨e, he⟩ := Q.exists_equiv_filtered_indices hL x σ
    exact ⟨e, fun i => by simp [S, he], funext fun i => by simp [z, he]⟩
  have ring_hom_ext_of_surjective_mod : ∀ {n : ℕ} (a : Fin n → L), (∀ m, a m ∈ (algebraMap K L).range) →
      resize_zero a len l ∈ (algebraMap K L).range := by
    intro n a ha
    unfold resize_zero
    split_ifs
    · exact ha _
    · exact zero_mem _
  fin_cases k <;> simp only [System.four_coordinate_blocks, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
    refine ring_hom_ext_of_surjective_mod _ fun m => ?_
  · refine (hS L _ (Q.exists_exponential_counting_parameters z) n₁ h₁').2 K (fun σ => ?_) m
    obtain ⟨e, -, he⟩ := key σ
    refine ⟨e.arrowCongr (Equiv.refl _), funext fun t => ?_⟩
    have h := Q.map_counting_parameter (σ : L →+* L) z t
    rw [he, Q.counting_parameters_reindex] at h
    exact h
  · refine (hS L _ (Q.den z) n₁ h₁).2 K (fun σ => ?_) m
    obtain ⟨e, -, he⟩ := key σ
    refine ⟨e.prodCongr (e.arrowCongr (Equiv.refl _)), funext fun t => ?_⟩
    have h := Q.map_denominator (σ : L →+* L) z t
    rw [he, Q.den_reindex] at h
    exact h
  · refine (hS L _ (Q.reduction_of_canonical_height_hypotheses S z) n₂ h₂').2 K (fun σ => ?_) m
    obtain ⟨e, h_loc_16074, he⟩ := key σ
    refine ⟨e.arrowCongr (Equiv.refl _), funext fun t => ?_⟩
    have h := Q.map_arithmetic_reduction (σ : L →+* L) S z t
    rw [he, Q.reduction_reindex S z e h_loc_16074] at h
    exact h
  · refine (hS L _ (Q.lie_word_functional_of_index_bounds S z) n₂ h₂).2 K (fun σ => ?_) m
    obtain ⟨e, h_loc_16074, he⟩ := key σ
    refine ⟨(e.prodCongr (Equiv.refl _)).prodCongr (e.arrowCongr (Equiv.refl _)), funext fun t => ?_⟩
    have h := Q.map_lie_word_functional (σ : L →+* L) S z t
    rw [he, Q.lie_functional_reindex S z e h_loc_16074] at h
    exact h

private lemma System.encard_filtered_image_le (hL : valued_multivariate_condition) (Q : System) {K L : Type} [Field K] [Field L] [Algebra K L]
    (x : Fin Q.N → K) (hx : Q.finite_lattice_configuration (algebraMap K L ∘ x)) :
    (Q.filtered_piece_le_homogeneous_image (algebraMap K (AlgebraicClosure K) ∘ x)).encard ≤ (Q.filtered_piece_le_homogeneous_image (algebraMap K L ∘ x)).encard := by
  let φ : AlgebraicClosure K →+* AlgebraicClosure L :=
    (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
  have hφ : φ ∘ (algebraMap K (AlgebraicClosure K) ∘ x) = algebraMap L (AlgebraicClosure L) ∘ (algebraMap K L ∘ x) :=
    funext fun p => by
      change (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) (algebraMap K _ (x p)) = _
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply K L (AlgebraicClosure L)]
      rfl
  calc _ ≤ (Q.filtered_piece_le_homogeneous_image (algebraMap L (AlgebraicClosure L) ∘ (algebraMap K L ∘ x))).encard := by
        refine Set.encard_le_encard_of_injOn (f := fun z => (z.1, φ ∘ z.2)) (fun z hz => ?_) ?_
        · have h := (hL Q _ _ φ (algebraMap K (AlgebraicClosure K) ∘ x)).2.1 z hz
          rw [hφ] at h
          exact h
        · intro z _ z' _ h
          simp only [Prod.mk.injEq] at h
          exact Prod.ext h.1 (funext fun p => φ.injective (congrFun h.2 p))
    _ = _ := ((hL Q L (AlgebraicClosure L) (algebraMap L _) _).2.2 hx).2.1

theorem multivariate_valuation_criterion : valuation_specialization_condition_9 := by
  intro h_loc_8905 h_loc_15176 h_loc_12715 h_arg_3723 h_loc_667 Q K L _ _ _ _ c x hQ hx hxL hc
  classical
  let filtration_height_data : Fin Q.N → AlgebraicClosure K := algebraMap K (AlgebraicClosure K) ∘ x
  have hxb : Q.DifferentialGenericPoint filtration_height_data := (h_loc_667 Q K (AlgebraicClosure K) (algebraMap K _) x).1.2 hx
  obtain ⟨hfin, T, hT⟩ := h_loc_12715 Q (AlgebraicClosure K) filtration_height_data hQ hxb
  have : Fintype (Q.filtered_piece_le_homogeneous_image filtration_height_data) := hfin.fintype
  have hcard : Fintype.card (Q.filtered_piece_le_homogeneous_image filtration_height_data) ≤ c := by
    have h := (Q.encard_filtered_image_le h_loc_667 x hxL).trans hc
    rwa [Set.encard_eq_coe_toFinset_card, Set.toFinset_card, Nat.cast_le] at h
  have hbase := (hQ.point _ filtration_height_data hxb).1
  have : Nonempty (Q.filtered_piece_le_homogeneous_image filtration_height_data) := ⟨⟨_, hbase⟩⟩
  have : Nonempty (Fin Q.N) := ⟨((hQ.point _ filtration_height_data hxb).2.2.1 _ hbase).choose⟩
  have : Nonempty (Fin Q.q) := ⟨hx.2.choose⟩
  let S : Q.filtered_piece_le_homogeneous_image filtration_height_data → Fin Q.r := fun i => i.1.1
  let n₁ := (Q.N + 1) ^ (c + 1) * (c + 1)
  let n₂ := Fintype.card (Q.filtered_piece_le_homogeneous_image filtration_height_data → Option (Fin Q.N) × Option (Fin Q.q)) +
    Fintype.card ((Q.filtered_piece_le_homogeneous_image filtration_height_data × Fin Q.q) × (Q.filtered_piece_le_homogeneous_image filtration_height_data → Option (Fin Q.N) × Option (Fin Q.q)))
  let len := n₁ + n₂ + Q.N
  have ten_101 : Q.N ^ Fintype.card (Q.filtered_piece_le_homogeneous_image filtration_height_data) ≤ (Q.N + 1) ^ (c + 1) :=
    (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
  have h₁' : Fintype.card (Q.filtered_piece_le_homogeneous_image filtration_height_data → Fin Q.N) ≤ n₁ := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact ten_101.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have h₁ : Fintype.card (Q.filtered_piece_le_homogeneous_image filtration_height_data × (Q.filtered_piece_le_homogeneous_image filtration_height_data → Fin Q.N)) ≤ n₁ := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, mul_comm]
    exact Nat.mul_le_mul ten_101 (by omega)
  have h₂' : Fintype.card (Q.filtered_piece_le_homogeneous_image filtration_height_data → Option (Fin Q.N) × Option (Fin Q.q)) ≤ n₂ := Nat.le_add_right _ _
  have h₂ : Fintype.card ((Q.filtered_piece_le_homogeneous_image filtration_height_data × Fin Q.q) × (Q.filtered_piece_le_homogeneous_image filtration_height_data → Option (Fin Q.N) × Option (Fin Q.q))) ≤ n₂ :=
    Nat.le_add_left _ _
  have hn₁ : n₁ ≤ len := by omega
  have hn₂ : n₂ ≤ len := by omega
  have hlen : 0 < len := lt_of_lt_of_le (by positivity) hn₁
  have : Nonempty (Fin len) := ⟨⟨0, hlen⟩⟩
  let A : Fin 4 → Fin len → AlgebraicClosure K := Q.four_coordinate_blocks S (fun i => i.1.2) n₁ n₂ len
  have hA : ∀ k l, A k l ∈ (algebraMap K (AlgebraicClosure K)).range :=
    Q.filtered_image_base_change h_loc_8905 h_loc_667 x h₁ h₁' h₂ h₂'
  let y : AlgebraicClosure K → K := Function.invFun (algebraMap K (AlgebraicClosure K))
  have hy : ∀ k l, algebraMap K _ (y (A k l)) = A k l := fun k l => Function.invFun_eq (hA k l)
  obtain ⟨R₀, R, j, hR₀, hT₀, hTR, hj, hρ⟩ := h_arg_3723 K (AlgebraicClosure K)
    (Finset.univ.image x ∪ Finset.univ.image fun kl : Fin 4 × Fin len => y (A kl.1 kl.2)) T
  obtain ⟨xR, graph_coordinates, hxR, h_mem_1236, hspec⟩ := hT R hTR
  have hx₀ : ∀ p, x p ∈ R₀ := fun p => hT₀ (by simp)
  have hw₀ : ∀ k l, y (A k l) ∈ R₀ := fun k l =>
    hT₀ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (k, l))))
  let x' : Fin Q.N → R₀ := fun p => ⟨x p, hx₀ p⟩
  let u : Fin Q.N → R₀ := fun p => if 0 < Q.wt p then x' p ^ (Q.W / (Q.wt p).toNat) else 0
  have hu : ∀ p, (u p : K) = Q.pow x p := fun p => by
    simp only [u, System.pow]; split_ifs <;> simp [x']
  have h_loc_8866 : ∀ {F : Type} [Field F] (f : R₀ →+* F) p, f (u p) = Q.pow (f ∘ x') p := fun f p => by
    simp only [u, System.pow]; split_ifs <;> simp
  let h_loc_9225 : Fin 4 → Fin len → R₀ := fun k l => ⟨y (A k l), hw₀ k l⟩
  let w : Fin 5 → Fin len → R₀ := ![h_loc_9225 0, h_loc_9225 1, h_loc_9225 2, h_loc_9225 3, resize_zero u len]
  have hw0 : w 0 = h_loc_9225 0 := rfl
  have hw1 : w 1 = h_loc_9225 1 := rfl
  have exists_norm_reduction : w 2 = h_loc_9225 2 := rfl
  have h_le_4175 : w 3 = h_loc_9225 3 := rfl
  have ring_hom_ext_of_surjective_mod : ∀ {R' : Type} [Zero R'] {n : ℕ} (g : Fin n → R') (h : n ≤ len) (p : Fin n),
      resize_zero g len ⟨p, lt_of_lt_of_le p.2 h⟩ = g p := fun g h p => by simp [resize_zero]
  refine ⟨R₀, x', len, w, hR₀, fun p => rfl, ?_, ?_⟩
  swap
  · ext a
    simp only [Set.mem_insert_iff, Set.mem_range]
    constructor
    · rintro (rfl | ⟨l, rfl⟩)
      · exact Or.inl rfl
      · show ((resize_zero u len l : R₀) : K) = 0 ∨ ∃ p, Q.pow x p = ((resize_zero u len l : R₀) : K)
        unfold resize_zero
        split_ifs with h
        · exact Or.inr ⟨_, (hu _).symm⟩
        · exact Or.inl rfl
    · rintro (rfl | ⟨p, rfl⟩)
      · exact Or.inl rfl
      · refine Or.inr ⟨⟨p, by omega⟩, ?_⟩
        show ((resize_zero u len ⟨p, _⟩ : R₀) : K) = _
        rw [ring_hom_ext_of_surjective_mod u (by omega) p, hu]
  intro L' _ _ ρ₀
  obtain ⟨ρ, h_loc_8969⟩ := hρ (AlgebraicClosure L') ((algebraMap L' (AlgebraicClosure L')).comp ρ₀)
  have key : ∀ (r : R₀) (a : R), algebraMap K (AlgebraicClosure K) r = (a : AlgebraicClosure K) →
      algebraMap L' (AlgebraicClosure L') (ρ₀ r) = ρ a := by
    intro r a h
    have : j r = a := Subtype.ext ((hj r).trans h)
    rw [← this, ← RingHom.comp_apply ρ, h_loc_8969]
    rfl
  let blo_106 : Q.filtered_piece_le_homogeneous_image filtration_height_data → Fin Q.N → AlgebraicClosure L' := fun i => ρ ∘ graph_coordinates i
  obtain ⟨h_arg_3315, h_arg_2850⟩ := hspec (AlgebraicClosure L') ρ
  have h_loc_19113 : ⇑(algebraMap L' (AlgebraicClosure L')) ∘ (⇑ρ₀ ∘ x') = ⇑ρ ∘ xR :=
    funext fun p => key _ _ (hxR p).symm
  have hzb : (fun i : Q.filtered_piece_le_homogeneous_image filtration_height_data => i.1.2) = fun i => R.val ∘ graph_coordinates i :=
    funext fun i => funext fun p => (h_mem_1236 i p).symm
  have h_mem_1975 : ∀ k l, algebraMap L' (AlgebraicClosure L') (ρ₀ (h_loc_9225 k l)) = Q.four_coordinate_blocks S blo_106 n₁ n₂ len k l := by
    intro k l
    have h : algebraMap K _ ((h_loc_9225 k l : R₀) : K) = ((Q.four_coordinate_blocks S graph_coordinates n₁ n₂ len k l : R) : AlgebraicClosure K) := by
      show algebraMap K _ (y (A k l)) = _
      rw [hy]
      exact (congrArg (fun z => Q.four_coordinate_blocks S z n₁ n₂ len k l) hzb).trans
        (Q.map_indexed_coefficient R.val.toRingHom S graph_coordinates n₁ n₂ len k l).symm
    exact (key _ _ h).trans (Q.map_indexed_coefficient _ _ _ _ _ _ _ _)
  have exists_ad_nilpotent_eigenvector_of_row_pairings : Q.DifferentialGenericPoint (ρ₀ ∘ x') := (h_loc_667 Q L' _ (algebraMap L' (AlgebraicClosure L')) (ρ₀ ∘ x')).1.1 (h_loc_19113 ▸ h_arg_3315)
  obtain ⟨hnum, hden, hlo_168, com_102⟩ := h_loc_15176 Q (AlgebraicClosure L') (Q.filtered_piece_le_homogeneous_image filtration_height_data) S blo_106 (ρ ∘ xR) hQ h_arg_3315 h_arg_2850
  have eva_108 : ∀ k, (∃ l, Q.four_coordinate_blocks S blo_106 n₁ n₂ len k l ≠ 0) → ∃ l, ρ₀ (h_loc_9225 k l) ≠ 0 := by
    rintro k ⟨l, hl⟩
    exact ⟨l, fun h => hl (by rw [← h_mem_1975, h, map_zero])⟩
  have h_loc_9509 : ∃ t, Q.reduction_of_canonical_height_hypotheses S blo_106 t ≠ 0 := by
    obtain ⟨t, ht⟩ := hlo_168
    obtain ⟨t', h⟩ := (com_102 ⊤).1 t
    refine ⟨t', fun h0 => ht ?_⟩
    rw [h0, map_zero] at h
    exact (Valuation.zero_iff _).1 (le_antisymm h zero_le)
  refine ⟨exists_ad_nilpotent_eigenvector_of_row_pairings, ?_, fun O => ?_⟩
  · intro i
    fin_cases i
    · exact eva_108 0 (exists_resize_symm_ne_zero h_loc_8905 _ h₁' hn₁ hnum)
    · exact eva_108 1 (exists_resize_symm_ne_zero h_loc_8905 _ h₁ hn₁ hden)
    · exact eva_108 2 (exists_resize_symm_ne_zero h_loc_8905 _ h₂' hn₂ h_loc_9509)
    · exact eva_108 3 (exists_resize_symm_ne_zero h_loc_8905 _ h₂ hn₂ hlo_168)
    · obtain ⟨p, hp, hp0⟩ := (hQ.point L' _ exists_ad_nilpotent_eigenvector_of_row_pairings).2.2.1 _ (hQ.point L' _ exists_ad_nilpotent_eigenvector_of_row_pairings).1
      refine ⟨⟨p, by omega⟩, ?_⟩
      show ρ₀ (resize_zero u len ⟨p, _⟩) ≠ 0
      rw [ring_hom_ext_of_surjective_mod u (by omega) p, h_loc_8866, System.pow, ite_eq_left (hQ.weights.2.2 p hp)]
      exact pow_ne_zero _ hp0
  obtain ⟨O', rfl⟩ := exists_valuation_subring_comap_eq (algebraMap L' (AlgebraicClosure L')) O
  obtain ⟨hgb, hbelow, h_loc_75⟩ := com_102 O'
  have wed_100 := comap_valuation_le_iff_3 (algebraMap L' (AlgebraicClosure L')) O'
  refine ⟨fun l => ?_, fun commuting_matrix_polynomial_relation => ⟨fun a => ?_, ?_⟩⟩
  · have h := (valuation_bound_of_card_le h_loc_8905 O' (Q.lie_word_functional_of_index_bounds S blo_106) (Q.reduction_of_canonical_height_hypotheses S blo_106) 1 h₂ h₂' hn₂).2
      (fun t => by simpa using hgb t)
    obtain ⟨l', hl'⟩ := h l
    refine ⟨l', (wed_100 _ _).2 ?_⟩
    rw [h_le_4175, exists_norm_reduction, h_mem_1975 3, h_mem_1975 2]
    simp only [one_pow, one_mul] at hl'
    exact hl'
  all_goals
    have hs := ((h_loc_667 Q L' _ (algebraMap L' (AlgebraicClosure L')) (ρ₀ ∘ x')).2.2 commuting_matrix_polynomial_relation).2.2 O'
  · rw [← hs.1 a, h_loc_19113, hbelow, System.hom_congruence_of_trace_nondegenerate, pow_mul]
    simp_rw [wed_100, hw0, hw1, h_mem_1975]
    have h := valuation_bound_of_card_le h_loc_8905 O' (Q.den blo_106) (Q.exists_exponential_counting_parameters blo_106)
      (algebraMap L' (AlgebraicClosure L') a ^ Q.W) h₁ h₁' hn₁
    simp only [map_mul, map_pow, h_mem_1975] at h ⊢
    exact h.symm
  · rw [← hs.2, h_loc_19113, h_loc_75, exists_uniform_upper_bound_iff, exists_uniform_upper_bound_iff]
    simp_rw [wed_100, exists_norm_reduction, h_le_4175, h_mem_1975]
    have h := valuation_bound_of_card_le h_loc_8905 O' (Q.reduction_of_canonical_height_hypotheses S blo_106) (Q.lie_word_functional_of_index_bounds S blo_106) 1 h₂' h₂ hn₂
    simp only [one_pow, one_mul] at h
    exact h.symm

end w_arith.PolynomialLinearAlgebra_1.Cone

module
public import P.Sized_M75717
public import P.Jump_M35996
public import P.BombieriLangHeightConjectureHolds_M88644

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.PolynomialRelations_11
open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.number_field_absolute_value_condition_33 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem polynomial_bounded_mono_2 {σ : Type} {b b' : ℕ} (h : b ≤ b') {p : MvPolynomial σ ℤ} (hp : Bounded_1 b p) :
    Bounded_1 b' p :=
  (bombieri_lang_height_conjecture_holds_1 σ σ b b' p 0).1 h hp

private theorem bounded_rename_of_le {σ τ : Type} (f : σ → τ) {b : ℕ} {p : MvPolynomial σ ℤ} (hp : Bounded_1 b p) :
    Bounded_1 b (rename f p) :=
  (bombieri_lang_height_conjecture_holds_1 σ τ b b p 0).2.2.2.2.2.2.2.2.2.1 hp f

private theorem bounded_one_sub_variable_mul {σ : Type} (i : σ) {b : ℕ} {q : MvPolynomial σ ℤ} (hq : Bounded_1 b q) :
    Bounded_1 (b + 2) (1 - X i * q) := by
  have h_loc_24861 : Bounded_1 (b + 1) (X i * q) := by
    have h := (bombieri_lang_height_conjecture_holds_1 σ σ 1 b (X i) q).2.2.2.2.2.2.1 ((bombieri_lang_height_conjecture_holds_1 σ σ 1 b (X i) q).2.2.1 i) hq
    rwa [add_comm] at h
  have hC : Bounded_1 (b + 1) (C 1 : MvPolynomial σ ℤ) :=
    (bombieri_lang_height_conjecture_holds_1 σ σ (b + 1) 0 (C 1) 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  have hneg : Bounded_1 (b + 1) (-(X i * q)) := (bombieri_lang_height_conjecture_holds_1 σ σ (b + 1) 0 (X i * q) 0).2.2.2.2.1 h_loc_24861
  have h := (bombieri_lang_height_conjecture_holds_1 σ σ (b + 1) 0 (C 1) (-(X i * q))).2.2.2.2.2.1 hC hneg
  rwa [map_one, ← sub_eq_add_neg] at h

private theorem map_aeval_int {σ A B F : Type} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B] [FunLike F A B]
    [RingHomClass F A B] (e : F) (v : σ → A) (P : MvPolynomial σ ℤ) :
    e (aeval v P) = aeval (fun i => e (v i)) P := by
  rw [← RingHom.coe_coe e, map_aeval, aeval_def, coe_eval₂Hom]
  congr 1
  exact RingHom.ext_int _ _

private theorem witt_constraint_standard_monomial (P : WeightedGenerators g M) :
    witt_constraint_polynomials (fun l => period_fraction_map g (P.standard_monomial l)) = P.valuation_approximation_of_dedekind := by
  ext F
  change F ∈ RingHom.ker _ ↔ F ∈ RingHom.ker _
  rw [RingHom.mem_ker, RingHom.mem_ker]
  let e : relative_polynomial g →+* period_scalar_algebra g := period_fraction_map g
  have h : aeval (fun l => period_fraction_map g (P.standard_monomial l)) F = e (aeval P.standard_monomial F) :=
    (map_aeval_int e P.standard_monomial F).symm
  rw [h, map_eq_zero_iff e e.injective]

private theorem ideal_membership_of_rename_span {σ κ : Type} (J : Ideal (MvPolynomial σ ℤ)) (f : κ → MvPolynomial σ ℤ)
    (hf : ∀ j, f j ∈ J) (h : MvPolynomial σ ℤ) (n : ℕ)
    (hn : (n : MvPolynomial (σ ⊕ Unit) ℤ) ∈ Ideal.span (Set.range (Sum.elim (fun j => rename Sum.inl (f j))
      fun _ : Unit => 1 - X (Sum.inr ()) * rename Sum.inl h))) :
    ∃ e : ℕ, h ^ e * C (n : ℤ) ∈ J := by
  let R := MvPolynomial σ ℤ ⧸ J
  let hR : R := Ideal.Quotient.mk J h
  let L := Localization.Away hR
  let v : σ ⊕ Unit → L :=
    Sum.elim (fun i => algebraMap R L (Ideal.Quotient.mk J (X i))) fun _ => IsLocalization.Away.invSelf hR
  let ψ : MvPolynomial (σ ⊕ Unit) ℤ →+* L := eval₂Hom (Int.castRingHom L) v
  have hψ : ∀ p : MvPolynomial σ ℤ, ψ (rename Sum.inl p) = algebraMap R L (Ideal.Quotient.mk J p) := by
    intro p
    have e : eval₂Hom (Int.castRingHom L) (v ∘ Sum.inl) = (algebraMap R L).comp (Ideal.Quotient.mk J) :=
      MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [v]
    simp only [ψ, coe_eval₂Hom, eval₂_rename]
    exact DFunLike.congr_fun e p
  have exists_det_difference_representation : Ideal.span (Set.range (Sum.elim (fun j => rename Sum.inl (f j))
      fun _ : Unit => 1 - X (Sum.inr ()) * rename Sum.inl h)) ≤ RingHom.ker ψ := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    rcases j with j | u
    · rw [Sum.elim_inl, hψ, Ideal.Quotient.eq_zero_iff_mem.mpr (hf j), map_zero]
    · rw [Sum.elim_inr, map_sub, map_one, map_mul, hψ]
      simp only [ψ, coe_eval₂Hom, eval₂_X, v, Sum.elim_inr]
      rw [mul_comm, IsLocalization.Away.mul_invSelf, sub_self]
  have h0 : algebraMap R L (n : R) = 0 := by
    have := exists_det_difference_representation hn
    rw [RingHom.mem_ker, map_natCast] at this
    rwa [map_natCast]
  obtain ⟨⟨m, hm⟩, hm0⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers hR) L _).mp h0
  obtain ⟨e, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.mp hm
  refine ⟨e, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  rw [map_mul, map_pow, map_natCast C, map_natCast]
  exact hm0

private theorem weighted_generators_growth_bound {G : ℕ → ℕ} (hG : Num_100 G) (hT : polynomial_growth_condition_2 G) {P : WeightedGenerators g M}
    {s B : ℕ} (hsB : s ≤ B) (hI : Fintype.card P.sta_100 ≤ B) (f : Fin (G s) → MvPolynomial P.sta_100 ℤ)
    (hf : ∀ j, f j ∈ P.valuation_approximation_of_dedekind ∧ Bounded_1 (G s) (f j))
    (hgen : ∀ F ∈ P.valuation_approximation_of_dedekind, ∃ a : ℕ, (G s)! ^ a • F ∈ Ideal.span (Set.range f))
    {α : Type} [Fintype α] (hα : Fintype.card α ≤ B) (V : α → MvPolynomial P.sta_100 ℤ) (h_le_2148 : ∀ a, Bounded_1 B (V a))
    (q : MvPolynomial P.sta_100 ℤ) (hqb : Bounded_1 B q) {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hq : C (N₀ : ℤ) * q ∈ (P.valuation_approximation_of_dedekind ⊔ Ideal.span (Set.range V)).radical) :
    C (((G^[3] B)! : ℕ) : ℤ) * q ∈ (P.valuation_approximation_of_dedekind ⊔ Ideal.span (Set.range V)).radical := by
  classical
  set J := P.valuation_approximation_of_dedekind ⊔ Ideal.span (Set.range V) with blo_104
  let F : (Fin (G s) ⊕ α) ⊕ Unit → MvPolynomial (P.sta_100 ⊕ Unit) ℤ :=
    Sum.elim (fun j => rename Sum.inl (Sum.elim f V j)) fun _ => 1 - X (Sum.inr ()) * rename Sum.inl q
  have h2B : 2 * B + 2 ≤ G B := by
    have h1 : (B + 2) ^ 2 ≤ (B + 2) ^ (B + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 := hG.2 B
    nlinarith
  have hsum : G s + (2 * B + 2) ≤ G^[2] B := hG.lev_100 (i := 1) (hG.1 hsB) h2B
  have submodule_independence : B + 2 ≤ G^[2] B := hG.add_le_iterate_succ_of_le_iterate_2 2 B
  have h_le_3485 : G s ≤ G^[2] B := by omega
  have hcard : Fintype.card (P.sta_100 ⊕ Unit) + Fintype.card ((Fin (G s) ⊕ α) ⊕ Unit) ≤ G^[2] B := by
    have hI' := hI
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin] at hI' ⊢
    omega
  have noe_100 : ∀ j, Bounded_1 (G^[2] B) (F j) := by
    rintro ((j | a) | u)
    · exact bounded_rename_of_le _ (polynomial_bounded_mono_2 h_le_3485 (hf j).2)
    · exact bounded_rename_of_le _ (polynomial_bounded_mono_2 (by omega) (h_le_2148 a))
    · exact polynomial_bounded_mono_2 submodule_independence (bounded_one_sub_variable_mul _ (bounded_rename_of_le _ hqb))
  have hz : ∀ x : P.sta_100 ⊕ Unit → ℂ, ∃ j, aeval x (F j) ≠ 0 := by
    intro x
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    have h_loc_25116 : ∀ p : MvPolynomial P.sta_100 ℤ, aeval x (rename Sum.inl p) = aeval (x ∘ Sum.inl) p :=
      fun p => by rw [aeval_rename]
    have hfz : ∀ j, aeval (x ∘ Sum.inl) (f j) = 0 := fun j => by rw [← h_loc_25116]; exact hcon (Sum.inl (Sum.inl j))
    have h_le_440 : ∀ a, aeval (x ∘ Sum.inl) (V a) = 0 := fun a => by rw [← h_loc_25116]; exact hcon (Sum.inl (Sum.inr a))
    have h_loc_16021 : J ≤ RingHom.ker (aeval (x ∘ Sum.inl) : MvPolynomial P.sta_100 ℤ →ₐ[ℤ] ℂ) := by
      refine sup_le (fun E hE => ?_) (Ideal.span_le.mpr (Set.range_subset_iff.mpr fun a => RingHom.mem_ker.mpr (h_le_440 a)))
      obtain ⟨a, ha⟩ := hgen E hE
      have hs : Ideal.span (Set.range f) ≤ RingHom.ker (aeval (x ∘ Sum.inl) : MvPolynomial P.sta_100 ℤ →ₐ[ℤ] ℂ) :=
        Ideal.span_le.mpr (Set.range_subset_iff.mpr fun j => RingHom.mem_ker.mpr (hfz j))
      have h0 := hs ha
      rw [RingHom.mem_ker, map_nsmul, nsmul_eq_mul] at h0
      rw [RingHom.mem_ker]
      refine (mul_eq_zero.mp h0).resolve_left ?_
      exact_mod_cast pow_ne_zero _ (Nat.factorial_ne_zero _)
    obtain ⟨m, hm⟩ := hq
    have h1 := h_loc_16021 hm
    rw [RingHom.mem_ker, map_pow, map_mul, aeval_C] at h1
    have hqz : aeval (x ∘ Sum.inl) q = 0 := by
      refine (mul_eq_zero.mp (eq_zero_of_pow_eq_zero h1)).resolve_left ?_
      simpa using hN₀.ne'
    have h3 := hcon (Sum.inr ())
    simp only [F, Sum.elim_inr, map_sub, map_one, map_mul, aeval_X, h_loc_25116, hqz, mul_zero, sub_zero] at h3
    exact one_ne_zero h3
  have hmem := (hT.2.1.2.2.2.1 (G^[2] B) (P.sta_100 ⊕ Unit) ((Fin (G s) ⊕ α) ⊕ Unit) F hcard noe_100 hz)
  have hN : G (G^[2] B) = G^[3] B := (Function.iterate_succ_apply' G 2 B).symm
  rw [hN] at hmem
  have hF : F = Sum.elim (fun j => rename Sum.inl (Sum.elim f V j))
      fun _ : Unit => 1 - X (Sum.inr ()) * rename Sum.inl q := rfl
  rw [hF] at hmem
  obtain ⟨e, he⟩ := ideal_membership_of_rename_span J (Sum.elim f V)
    (fun j => by
      rcases j with j | a
      · exact Ideal.mem_sup_left (hf j).1
      · exact Ideal.mem_sup_right (Ideal.subset_span ⟨a, rfl⟩)) q _ hmem
  refine ⟨e + 1, ?_⟩
  have h : (C (((G^[3] B)! : ℕ) : ℤ) * q) ^ (e + 1) =
      (C (((G^[3] B)! : ℕ) : ℤ) ^ e * q) * (q ^ e * C (((G^[3] B)! : ℕ) : ℤ)) := by ring
  rw [h]
  exact J.mul_mem_left _ he

theorem weighted_frame_evaluation_bound {G : ℕ → ℕ} (hG : Num_100 G) (hT : polynomial_growth_condition_2 G) {P : WeightedGenerators g M}
    {s B : ℕ} (hP : WeightedGeneratorSizeBound P s) (hsB : s ≤ B) (hlo_168 : polynomial_level_condition g M)
    {c : ℕ} (hc : 0 < c) (W : Frame g M → MvPolynomial P.sta_100 ℤ)
    (hW : ∀ f, aeval P.standard_monomial (W f) = c * algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (frame_index M f))
    (h_le_6269 : ∀ f, Bounded_1 B (W f)) (D : (Fin g → Der_100 g M) → MvPolynomial P.sta_100 ℤ)
    (hD : ∀ E, aeval P.standard_monomial (D E) = c * algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (rank_index_polynomial M E))
    (h_loc_20842 : ∀ E, Bounded_1 B (D E)) {r : ℕ} (ch : Fin r → MvPolynomial P.sta_100 ℤ)
    (hch : ∀ k, ∃ n : (Der_100 g 2 → Der_100 g M) → ℤ, (∀ σ, n σ ≠ 0 → derivation_index_compatibility σ) ∧
      aeval P.standard_monomial (ch k) = algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (polynomial_index_of_multiplicities M n))
    (h_le_3899 : ∀ k, Bounded_1 B (ch k))
:
    ∃ N : ℕ, 0 < N ∧ N ∣ (G^[3] B)! ∧ ∀ k,
      C (N : ℤ) * ch k ∈ (P.valuation_approximation_of_dedekind ⊔ Ideal.span (Set.range W)).radical ∧
        C (N : ℤ) * ch k ∈ (P.valuation_approximation_of_dedekind ⊔ Ideal.span (Set.range D)).radical := by
  classical
  obtain ⟨N₀, hN₀, h_arg_10082⟩ := P.frame_polynomial_relation hlo_168.2.2.2.2.2.2.2.1 hc W hW D hD ch hch
  obtain ⟨τ, _, y, hy, extended_function_family⟩ := hP.sized
  have hc := extended_function_family.2.1
  simp only [Fintype.card_sum, Fintype.card_option] at hc
  have hI : Fintype.card P.sta_100 ≤ B := by simp only [Fintype.card_sum]; omega
  have hframe : Fintype.card (Frame g M) ≤ B := by omega
  have h_loc_14348 : Fintype.card (Fin g → Der_100 g M) ≤ B := by omega
  obtain ⟨f, hf, hgen⟩ := hT.2.2.1 (FinitelyIndexedField.mk (period_scalar_algebra g) τ y hy) s P.sta_100
    (fun l => period_fraction_map g (P.standard_monomial l)) ⟨extended_function_family.1, by simp only [Fintype.card_sum]; omega,
      fun l => extended_function_family.2.2 (Sum.inl l)⟩
  rw [witt_constraint_standard_monomial] at hf hgen
  refine ⟨(G^[3] B)!, Nat.factorial_pos _, dvd_rfl, fun k => ⟨?_, ?_⟩⟩
  · exact weighted_generators_growth_bound hG hT hsB hI f hf hgen hframe W h_le_6269 (ch k) (h_le_3899 k) hN₀ (h_arg_10082 k).1
  · exact weighted_generators_growth_bound hG hT hsB hI f hf hgen h_loc_14348 D h_loc_20842 (ch k) (h_le_3899 k) hN₀ (h_arg_10082 k).2

end w_arith.AbelianHeights_1.PolynomialRelations_11

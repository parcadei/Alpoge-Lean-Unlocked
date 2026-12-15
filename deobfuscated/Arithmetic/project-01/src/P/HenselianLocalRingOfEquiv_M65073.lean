module
public import P.DerivationEvalOfSingleCoordinate_M74831

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Polynomial IsLocalRing

section Core

variable {A B : Type} [CommRing A] [CommRing B] [IsDomain A] [IsDomain B] [Algebra A B]
  [IsDiscreteValuationRing A] [IsDiscreteValuationRing B] [IsLocalHom (algebraMap A B)]

private theorem exists_tame_ramification_index [Module.Finite A B] [Module.Free A B] [FaithfulSMul A B]
    (l : ℕ) (hl : l.Prime) (h_loc_10252 : (l : A) ∈ maximalIdeal A)
    (hn : ¬ l ∣ Module.finrank A B) {π : A} (hπ : Irreducible π) {ϖ : B} (hϖ : Irreducible ϖ) :
    ∃ (e : ℕ) (u : B), IsUnit u ∧ algebraMap A B π = ϖ ^ e * u ∧ ¬ l ∣ e ∧
      Algebra.IsSeparable (ResidueField A) (ResidueField B) ∧
      FiniteDimensional (ResidueField A) (ResidueField B) := by
  classical
  have h_loc_10901 : algebraMap A B π ≠ 0 := fun h0 =>
    hπ.ne_zero ((FaithfulSMul.algebraMap_injective A B) (by rw [h0, map_zero]))
  obtain ⟨e, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h_loc_10901 hϖ
  have tan_101 : maximalIdeal B ≠ ⊥ := IsDiscreteValuationRing.not_a_field B
  have h_loc_4767 : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B ^ e := by
    rw [hπ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton, hu, hϖ.maximalIdeal_eq,
      Ideal.span_singleton_pow, mul_comm, Ideal.span_singleton_mul_right_unit u.isUnit]
  have hsub : ∀ Q : (maximalIdeal A).primesOver B, Q.1 = maximalIdeal B := by
    rintro ⟨Q, hQp, hQl⟩
    have h_ne_zero_368 : Q ≠ ⊥ := fun hQ => h_loc_10901 (by
      have h1 : π ∈ Q.under A := hQl.over ▸ (mem_maximalIdeal _).2 hπ.not_isUnit
      rwa [Ideal.under_def, Ideal.mem_comap, hQ, Ideal.mem_bot] at h1)
    exact IsLocalRing.eq_maximalIdeal (hQp.isMaximal h_ne_zero_368)
  have h_mem_1694 : maximalIdeal B ∈ (maximalIdeal A).primesOver B := ⟨inferInstance, inferInstance⟩
  have : Subsingleton ((maximalIdeal A).primesOver B) :=
    ⟨fun a b => Subtype.ext ((hsub a).trans (hsub b).symm)⟩
  have : Fintype ((maximalIdeal A).primesOver B) :=
    ((Set.finite_singleton (maximalIdeal B)).subset fun Q hQ => hsub ⟨Q, hQ⟩).fintype
  have hsum := Ideal.sum_ramification_inertia_eq_finrank (maximalIdeal A) B
  rw [Fintype.sum_subsingleton _ ⟨maximalIdeal B, h_mem_1694⟩] at hsum
  dsimp only at hsum
  have hpne : (maximalIdeal A).map (algebraMap A B) ≠ ⊥ := h_loc_4767 ▸ pow_ne_zero e tan_101
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (maximalIdeal A) (maximalIdeal B) hpne,
    h_loc_4767, multiplicity_pow_self_of_prime (Ideal.prime_of_isPrime tan_101 inferInstance),
    Ideal.inertiaDeg_eq_of_isMaximal (maximalIdeal A) (maximalIdeal B)] at hsum
  have hf : ¬ l ∣ Module.finrank (ResidueField A) (ResidueField B) := fun h =>
    hn (hsum ▸ dvd_mul_of_dvd_right h e)
  have he : ¬ l ∣ e := fun h => hn (hsum ▸ dvd_mul_of_dvd_left h _)
  have hfin : FiniteDimensional (ResidueField A) (ResidueField B) :=
    Module.finite_of_finrank_pos (Nat.pos_of_ne_zero fun h0 => hf (h0 ▸ dvd_zero l))
  have : CharP (ResidueField A) l := by
    rwa [CharP.charP_iff_prime_eq_zero hl, ← map_natCast (residue A), residue_eq_zero_iff]
  have : ExpChar (ResidueField A) l := ExpChar.prime hl
  obtain ⟨k, hk⟩ := finInsepDegree_eq_pow (ResidueField A) (ResidueField B) l
  have hsep : Algebra.IsSeparable (ResidueField A) (ResidueField B) := by
    rw [isSeparable_iff_finInsepDegree_eq_one, hk]
    rcases k with _ | k
    · rfl
    · exfalso
      apply hf
      rw [← Field.finSepDegree_mul_finInsepDegree, hk, pow_succ]
      exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  exact ⟨e, u, u.isUnit, by rw [hu, mul_comm], he, hsep, hfin⟩

private theorem residue_aeval_eq_aeval_map_residue (P : A[X]) (x : B) :
    residue B (aeval x P) = aeval (residue B x) (P.map (residue A)) := by
  rw [aeval_def, hom_eval₂, aeval_def, eval₂_map]
  congr 1

private theorem exists_monic_simple_residue_lift [HenselianLocalRing B]
    (hsep : Algebra.IsSeparable (ResidueField A) (ResidueField B))
    (hfin : FiniteDimensional (ResidueField A) (ResidueField B)) :
    ∃ (h : A[X]) (ω : B), h.Monic ∧ aeval ω h = 0 ∧ IsUnit (aeval ω (derivative h)) ∧
      ∀ b : B, ∃ c ∈ Algebra.adjoin A {ω}, b - c ∈ maximalIdeal B := by
  classical
  obtain ⟨α, hα⟩ := Field.exists_primitive_element (ResidueField A) (ResidueField B)
  have hint : IsIntegral (ResidueField A) α := Algebra.IsSeparable.isIntegral _ α
  have hgm : (minpoly (ResidueField A) α).Monic := minpoly.monic hint
  have hgs : (minpoly (ResidueField A) α).Separable := Algebra.IsSeparable.isSeparable _ α
  obtain ⟨q, hq⟩ := map_surjective (residue A) residue_surjective (minpoly (ResidueField A) α)
  obtain ⟨h, is_unit_of_matrix_base_change, -, h_monic_17⟩ := lifts_and_natDegree_eq_and_monic (mem_lifts _ |>.2 ⟨q, hq⟩) hgm
  obtain ⟨b₀, hb₀⟩ := residue_surjective α
  have has_deriv_at_radial_eval : ∀ x : B, residue B x = α → IsUnit (aeval x (derivative h)) := fun x hx => by
    rw [← notMem_maximalIdeal, ← residue_eq_zero_iff, residue_aeval_eq_aeval_map_residue,
      ← derivative_map, is_unit_of_matrix_base_change, hx]
    exact hgs.aeval_derivative_ne_zero (minpoly.aeval _ α)
  obtain ⟨ω, scaled_root_bound, hω⟩ := HenselianLocalRing.is_henselian (h.map (algebraMap A B))
    (h_monic_17.map _) b₀ (by
      rw [eval_map_algebraMap, ← residue_eq_zero_iff, residue_aeval_eq_aeval_map_residue, is_unit_of_matrix_base_change, hb₀]
      exact minpoly.aeval _ α) (by
      rw [derivative_map, eval_map_algebraMap]
      exact has_deriv_at_radial_eval b₀ hb₀)
  have h_loc_12814 : residue B ω = α := by
    rw [← residue_eq_zero_iff, map_sub, sub_eq_zero] at hω
    rw [hω, hb₀]
  refine ⟨h, ω, h_monic_17, by rwa [IsRoot, eval_map_algebraMap] at scaled_root_bound, has_deriv_at_radial_eval ω h_loc_12814, fun b => ?_⟩
  have hb : residue B b ∈ (IntermediateField.adjoin (ResidueField A) {α}).toSubalgebra := by
    rw [hα]; trivial
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at hb
  obtain ⟨p, hp⟩ := hb
  obtain ⟨P, hP⟩ := map_surjective (residue A) residue_surjective p
  refine ⟨aeval ω P, aeval_mem_adjoin_singleton A ω, ?_⟩
  rw [← residue_eq_zero_iff, map_sub, residue_aeval_eq_aeval_map_residue, hP, h_loc_12814, sub_eq_zero]
  exact hp.symm

private theorem is_unit_nat_cast_of_not_dvd {R : Type*} [CommRing R] [IsLocalRing R] {l e : ℕ}
    (hl : l.Prime) (h_loc_16046 : (l : R) ∈ maximalIdeal R) (he : ¬ l ∣ e) : IsUnit (e : R) := by
  obtain ⟨a, b, hab⟩ : IsCoprime (e : ℤ) (l : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
    exact Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hl).2 he)
  have h1 : (a : R) * e + (b : R) * l = 1 := by
    exact_mod_cast congrArg (fun z : ℤ => (z : R)) hab
  by_contra eva_108
  have hm : (e : R) ∈ maximalIdeal R := (mem_maximalIdeal _).2 (mem_nonunits_iff.2 eva_108)
  have h2 : (1 : R) ∈ maximalIdeal R :=
    h1 ▸ Ideal.add_mem _ (Ideal.mul_mem_left _ _ hm) (Ideal.mul_mem_left _ _ h_loc_16046)
  exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 h2)

private theorem is_unit_of_sub_mem_maximal_ideal {R : Type*} [CommRing R] [IsLocalRing R]
    {a c : R} (ha : IsUnit a) (h : a - c ∈ maximalIdeal R) : IsUnit c := by
  by_contra hc
  have hc' : c ∈ maximalIdeal R := (mem_maximalIdeal _).2 (mem_nonunits_iff.2 hc)
  have ha' : a ∈ maximalIdeal R := by simpa using Ideal.add_mem _ h hc'
  exact mem_nonunits_iff.1 ((mem_maximalIdeal _).1 ha') ha

omit [IsDomain B] [IsDiscreteValuationRing B] in
private theorem tame_uniformizer_unit_relation [HenselianLocalRing B] {ω : B}
    (hres : ∀ b : B, ∃ c ∈ Algebra.adjoin A {ω}, b - c ∈ maximalIdeal B)
    (l : ℕ) (hl : l.Prime) (h_loc_10252 : (l : A) ∈ maximalIdeal A) {π : A} {h_arg_4253 u : B} {e : ℕ}
    (hu : IsUnit u) (h_arg_476 : Irreducible h_arg_4253) (he : ¬ l ∣ e) (hπ : algebraMap A B π = h_arg_4253 ^ e * u) :
    ∃ ϖ w : B, Irreducible ϖ ∧ IsUnit w ∧ w ∈ Algebra.adjoin A {ω} ∧
      ϖ ^ e = algebraMap A B π * w := by
  have hle_127 : (l : B) ∈ maximalIdeal B := by
    simpa using map_nonunit (algebraMap A B) _ h_loc_10252
  have he0 : e ≠ 0 := fun h => he (h ▸ dvd_zero l)
  obtain ⟨c, h_loc_24499, hc⟩ := hres ↑hu.unit⁻¹
  have hcu : IsUnit c := is_unit_of_sub_mem_maximal_ideal (Units.isUnit _) hc
  have huc : u * c - 1 ∈ maximalIdeal B := by
    have h' : u * c - 1 = -(u * (↑hu.unit⁻¹ - c)) := by
      rw [mul_sub, hu.mul_val_inv]
      ring
    rw [h']
    exact (Ideal.neg_mem_iff _).2 (Ideal.mul_mem_left _ _ hc)
  obtain ⟨y, hy, hy1⟩ := HenselianLocalRing.is_henselian (X ^ e - C (u * c))
    (monic_X_pow_sub_C _ he0) 1 (by simpa using (Ideal.neg_mem_iff _).2 huc)
    (by simpa [derivative_X_pow] using is_unit_nat_cast_of_not_dvd hl hle_127 he)
  have h_loc_99 : IsUnit y :=
    is_unit_of_sub_mem_maximal_ideal isUnit_one (by simpa using (Ideal.neg_mem_iff _).2 hy1)
  have hy' : y ^ e = u * c := by simpa [sub_eq_zero] using hy
  refine ⟨h_arg_4253 * y, c, (irreducible_mul_isUnit h_loc_99).2 h_arg_476, hcu, h_loc_24499, ?_⟩
  rw [mul_pow, hy', hπ]
  ring

omit [IsLocalHom (algebraMap A B)] in
private theorem adjoin_residue_lift_uniformizer_eq_top [Module.Finite A B] {ω ϖ w : B}
    (hres : ∀ b : B, ∃ c ∈ Algebra.adjoin A {ω}, b - c ∈ maximalIdeal B) {π : A}
    (hπ : Irreducible π) (hϖ : Irreducible ϖ) {e : ℕ}
    (heq : ϖ ^ e = algebraMap A B π * w) : Algebra.adjoin A {ω, ϖ} = ⊤ := by
  set C := Algebra.adjoin A ({ω, ϖ} : Set B)
  have h_le_5793 : Algebra.adjoin A {ω} ≤ C := Algebra.adjoin_mono (by simp)
  have h_mem_1085 : ϖ ∈ C := Algebra.subset_adjoin (by simp)
  have hmax : maximalIdeal B = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ
  have exists_square_parameter_configuration : ∀ k : ℕ, ∀ b : B, ∃ c ∈ C, ∃ d : B, b = c + ϖ ^ k * d := by
    intro k
    induction k with
    | zero => exact fun b => ⟨0, C.zero_mem, b, by simp⟩
    | succ k ih =>
      intro b
      obtain ⟨c, hc, d, rfl⟩ := ih b
      obtain ⟨c', hc', hm⟩ := hres d
      rw [hmax, Ideal.mem_span_singleton'] at hm
      obtain ⟨d', hd'⟩ := hm
      refine ⟨c + ϖ ^ k * c', C.add_mem hc (C.mul_mem (C.pow_mem h_mem_1085 k) (h_le_5793 hc')), d', ?_⟩
      rw [pow_succ]
      linear_combination (-ϖ ^ k) * hd'
  have h_mem_2018 : π ∈ maximalIdeal A := (mem_maximalIdeal π).2 (mem_nonunits_iff.2 hπ.not_isUnit)
  have htop : (⊤ : Submodule A B) ≤ Subalgebra.toSubmodule C ⊔ maximalIdeal A • ⊤ := by
    intro b _
    obtain ⟨c, hc, d, rfl⟩ := exists_square_parameter_configuration e b
    rw [heq]
    refine Submodule.add_mem_sup hc ?_
    rw [show algebraMap A B π * w * d = π • (w * d) by rw [Algebra.smul_def]; ring]
    exact Submodule.smul_mem_smul h_mem_2018 Submodule.mem_top
  have hle := Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
    (jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge htop
  exact eq_top_iff.2 fun b _ => hle Submodule.mem_top

private theorem exists_tame_extension_generators [HenselianLocalRing B] [Module.Finite A B] [Module.Free A B]
    [FaithfulSMul A B] (l : ℕ) (hl : l.Prime) (h_loc_10252 : (l : A) ∈ maximalIdeal A)
    (hn : ¬ l ∣ Module.finrank A B) :
    ∃ (h : A[X]) (ω ϖ w : B) (π : A) (e : ℕ), h.Monic ∧ aeval ω h = 0 ∧
      IsUnit (aeval ω (derivative h)) ∧ π ≠ 0 ∧ ¬ l ∣ e ∧ ϖ ^ e = algebraMap A B π * w ∧
      IsUnit w ∧ w ∈ Algebra.adjoin A {ω} ∧ Algebra.adjoin A {ω, ϖ} = ⊤ := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  obtain ⟨h_arg_4253, h_arg_476⟩ := IsDiscreteValuationRing.exists_irreducible B
  obtain ⟨e, u, hu, h_loc_15252, he, hsep, hfin⟩ := exists_tame_ramification_index l hl h_loc_10252 hn hπ h_arg_476
  obtain ⟨h, ω, h_monic_17, scaled_root_bound, has_deriv_at_radial_eval, hres⟩ := exists_monic_simple_residue_lift (A := A) (B := B) hsep hfin
  obtain ⟨ϖ, w, hϖ, hw, h_lt_62, heq⟩ :=
    tame_uniformizer_unit_relation hres l hl h_loc_10252 hu h_arg_476 he h_loc_15252
  exact ⟨h, ω, ϖ, w, π, e, h_monic_17, scaled_root_bound, has_deriv_at_radial_eval, hπ.ne_zero, he, heq, hw, h_lt_62,
    adjoin_residue_lift_uniformizer_eq_top hres hπ hϖ heq⟩

end Core

section PoleBoundData

variable {F₀ K : Type} [Field F₀] [Field K] [Algebra F₀ K]

private def valuation_subring_base_inclusion (E : IntermediateField F₀ K) (O : ValuationSubring K) :
    O.comap (algebraMap F₀ K) →+* O.comap (algebraMap E K) :=
  ((algebraMap F₀ E).comp (O.comap (algebraMap F₀ K)).subtype).codRestrict _ fun a => by
    change algebraMap E K (algebraMap F₀ E a) ∈ O
    rw [← IsScalarTower.algebraMap_apply]
    exact a.2

private def valuation_subring_equiv {F₁ F₂ : Type} [Field F₁] [Field F₂] (σ : F₁ ≃+* F₂)
    (W : ValuationSubring F₁) (V : ValuationSubring F₂) (h : ∀ x, x ∈ W ↔ σ x ∈ V) : W ≃+* V where
  toFun x := ⟨σ x.1, (h x.1).1 x.2⟩
  invFun y := ⟨σ.symm y, (h _).2 (by rw [σ.apply_symm_apply]; exact y.2)⟩
  left_inv x := Subtype.ext (σ.symm_apply_apply x.1)
  right_inv y := Subtype.ext (σ.apply_symm_apply y.1)
  map_mul' x y := Subtype.ext (map_mul σ x.1 y.1)
  map_add' x y := Subtype.ext (map_add σ x.1 y.1)

private theorem henselian_local_ring_of_equiv {R S : Type} [CommRing R] [CommRing S]
    [HenselianLocalRing R] (σ : R ≃+* S) : HenselianLocalRing S := by
  have : IsLocalRing S := σ.isLocalRing
  refine ⟨fun f hf a₀ h₁ h₂ => ?_⟩
  have exi_115 : ∀ (g : S[X]) (x : S), (g.map (σ.symm : S →+* R)).eval (σ.symm x) = σ.symm (g.eval x) :=
    fun g x => by rw [eval_map]; exact eval₂_at_apply (σ.symm : S →+* R) x
  obtain ⟨a, ha, ha'⟩ := HenselianLocalRing.is_henselian (f.map (σ.symm : S →+* R))
    (hf.map _) (σ.symm a₀) (by
      rw [exi_115, mem_maximalIdeal, mem_nonunits_iff, MulEquiv.isUnit_map]
      exact h₁) (by
      rw [derivative_map, exi_115]
      exact h₂.map σ.symm)
  refine ⟨σ a, ?_, ?_⟩
  · have := exi_115 f (σ a)
    rw [σ.symm_apply_apply] at this
    rw [IsRoot, ← σ.symm.injective.eq_iff, ← this, map_zero]
    exact ha
  · rw [mem_maximalIdeal, mem_nonunits_iff] at ha' ⊢
    refine fun hu => ha' ?_
    rw [← σ.symm_apply_apply a, ← map_sub]
    exact hu.map σ.symm

private theorem henselian_discrete_extension_criterion [CharZero F₀] (hD : valuation_integrality_condition_5)
    (hH : valuation_adjoin_condition_1) (E : IntermediateField F₀ K) (O : ValuationSubring K)
    [FiniteDimensional F₀ E] (h_loc_6526 : IsDiscreteValuationRing (O.comap (algebraMap F₀ K)))
    (h_arg_7099 : HenselianLocalRing (O.comap (algebraMap F₀ K))) :
    IsDiscreteValuationRing (O.comap (algebraMap E K)) ∧
      HenselianLocalRing (O.comap (algebraMap E K)) := by
  set B := O.comap (algebraMap E K) with h_arg_4920
  let σ : F₀ ≃+* (⊥ : IntermediateField F₀ E) :=
    (IntermediateField.botEquiv F₀ E).symm.toRingEquiv
  have hσ : ∀ x : F₀, algebraMap (⊥ : IntermediateField F₀ E) E (σ x) = algebraMap F₀ E x :=
    fun x => congrArg Subtype.val ((IntermediateField.botEquiv F₀ E).symm.commutes x)
  let eA := valuation_subring_equiv σ (O.comap (algebraMap F₀ K))
    (B.comap (algebraMap (⊥ : IntermediateField F₀ E) E)) fun x => by
      simp only [h_arg_4920, ValuationSubring.mem_comap]
      rw [hσ, ← IsScalarTower.algebraMap_apply]
  have : FiniteDimensional (⊥ : IntermediateField F₀ E) E :=
    Module.Finite.of_restrictScalars_finite F₀ _ _
  have h1 := IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing eA
  have h2 := henselian_local_ring_of_equiv eA
  have h_loc_4519 := hD F₀ E ⊥ B inferInstance h1 ⊤ bot_le
  have h_loc_4725 := hH F₀ E ⊥ B inferInstance h1 h2 ⊤ bot_le
  let τ : (⊤ : IntermediateField F₀ E) ≃+* E := IntermediateField.topEquiv.toRingEquiv
  let eB := valuation_subring_equiv τ (B.comap (algebraMap (⊤ : IntermediateField F₀ E) E)) B
    fun x => Iff.rfl
  exact ⟨IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing eB,
    henselian_local_ring_of_equiv eB⟩

private theorem dvd_pow_of_nonunit {R : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {a b : R} (ha : a ≠ 0) (ha' : ¬ IsUnit a) (hb : b ≠ 0) :
    ∃ n : ℕ, b ∣ a ^ n := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨i, hi⟩ := IsDiscreteValuationRing.associated_pow_irreducible ha hϖ
  obtain ⟨j, hj⟩ := IsDiscreteValuationRing.associated_pow_irreducible hb hϖ
  have mul_vec_mem_kernel : i ≠ 0 := fun h => ha' (hi.isUnit_iff.2 (by simp [h]))
  refine ⟨j, hj.dvd_iff_dvd_left.2 ?_⟩
  rw [(hi.pow_pow (n := j)).dvd_iff_dvd_right, ← pow_mul]
  exact pow_dvd_pow ϖ (Nat.le_mul_of_pos_left j (Nat.pos_of_ne_zero mul_vec_mem_kernel))

private theorem mem_valuation_subring_of_integral_extension {E : Type} [Field E] [Algebra F₀ E]
    [Algebra.IsIntegral F₀ E] (V : ValuationSubring E)
    (hV : ∀ y : F₀, algebraMap F₀ E y ∈ V) (y : E) : y ∈ V := by
  obtain ⟨p, hp, hpy⟩ := Algebra.IsIntegral.isIntegral (R := F₀) y
  let g : F₀ →+* V := (algebraMap F₀ E).codRestrict V hV
  have hint : IsIntegral V y := by
    refine ⟨p.map g, hp.map g, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hpy
  obtain ⟨v, wed_100⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  rw [← wed_100]
  exact v.2

private theorem henselian_comap_of_finite_extension (hU : valuation_unique_of_henselian_comap)
    (E : IntermediateField F₀ K) (O : ValuationSubring K) [FiniteDimensional F₀ E]
    (h_loc_6526 : IsDiscreteValuationRing (O.comap (algebraMap F₀ K)))
    (h_arg_7099 : HenselianLocalRing (O.comap (algebraMap F₀ K))) :
    letI := (valuation_subring_base_inclusion E O).toAlgebra
    Algebra.IsIntegral (O.comap (algebraMap F₀ K)) (O.comap (algebraMap E K)) := by
  let := (valuation_subring_base_inclusion E O).toAlgebra
  let f : O.comap (algebraMap F₀ K) →+* E :=
    (algebraMap F₀ E).comp (O.comap (algebraMap F₀ K)).subtype
  have hcomap : (O.comap (algebraMap E K)).comap (algebraMap F₀ E) =
      O.comap (algebraMap F₀ K) := by
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
  have hmem : ∀ V : ValuationSubring E, Set.range f ⊆ V.toSubring →
      ∀ x : O.comap (algebraMap E K), (x : E) ∈ V := by
    intro V hV x
    by_cases hVc : V.comap (algebraMap F₀ E) = (O.comap (algebraMap E K)).comap (algebraMap F₀ E)
    · have h_loc_22534 : HenselianLocalRing ((O.comap (algebraMap E K)).comap (algebraMap F₀ E)) := by
        rw [hcomap]
        exact h_arg_7099
      have := hU F₀ E (Algebra.IsAlgebraic.of_finite F₀ E) _ _ h_loc_22534 hVc.symm
      rw [← this]
      exact x.2
    · rw [hcomap] at hVc
      have hle : O.comap (algebraMap F₀ K) ≤ V.comap (algebraMap F₀ E) := fun a ha =>
        hV ⟨⟨a, ha⟩, rfl⟩
      obtain ⟨z, hzV, h_analytic_18⟩ : ∃ z : F₀, z ∈ V.comap (algebraMap F₀ E) ∧
          z ∉ O.comap (algebraMap F₀ K) := by
        by_contra hcon
        push Not at hcon
        exact hVc (le_antisymm hcon hle)
      have h_loc_8439 : z ≠ 0 := fun h => h_analytic_18 (h ▸ (O.comap (algebraMap F₀ K)).zero_mem)
      have hzi : z⁻¹ ∈ O.comap (algebraMap F₀ K) :=
        ((O.comap (algebraMap F₀ K)).mem_or_inv_mem z).resolve_left h_analytic_18
      have szp_100 : ∀ y : F₀, algebraMap F₀ E y ∈ V := by
        intro y
        by_cases hyA : y ∈ O.comap (algebraMap F₀ K)
        · exact hV ⟨⟨y, hyA⟩, rfl⟩
        have hy0 : y ≠ 0 := fun h => hyA (h ▸ (O.comap (algebraMap F₀ K)).zero_mem)
        have hyi : y⁻¹ ∈ O.comap (algebraMap F₀ K) :=
          ((O.comap (algebraMap F₀ K)).mem_or_inv_mem y).resolve_left hyA
        let a : O.comap (algebraMap F₀ K) := ⟨z⁻¹, hzi⟩
        let b : O.comap (algebraMap F₀ K) := ⟨y⁻¹, hyi⟩
        have ha0 : a ≠ 0 := fun h => inv_ne_zero h_loc_8439 (congrArg Subtype.val h)
        have analytic_polynomial_condition_of_special_linear : b ≠ 0 := fun h => inv_ne_zero hy0 (congrArg Subtype.val h)
        have ha' : ¬ IsUnit a := fun hu => by
          obtain ⟨c, hc⟩ := hu.exists_right_inv
          have h1 : z⁻¹ * (c : F₀) = 1 := by simpa [a] using congrArg Subtype.val hc
          exact h_analytic_18 (by rw [← inv_inv z, ← eq_inv_of_mul_eq_one_right h1]; exact c.2)
        obtain ⟨n, c, hc⟩ := dvd_pow_of_nonunit ha0 ha' analytic_polynomial_condition_of_special_linear
        have definable_irreducible_chart_criterion : y = (c : F₀) * z ^ n := by
          have hcF : (z⁻¹) ^ n = y⁻¹ * (c : F₀) := by simpa [a, b] using congrArg Subtype.val hc
          have hme_111 : z ^ n ≠ 0 := pow_ne_zero n h_loc_8439
          rw [inv_pow] at hcF
          field_simp at hcF
          linear_combination hcF
        rw [definable_irreducible_chart_criterion, map_mul, map_pow]
        exact V.mul_mem _ _ (hV ⟨c, rfl⟩) (V.pow_mem hzV n)
      exact mem_valuation_subring_of_integral_extension V szp_100 x
  have h_mem_1736 : Subring.closure (Set.range f) = f.range := by
    rw [← RingHom.coe_range, Subring.closure_eq]
  constructor
  intro x
  have hx : (x : E) ∈ (integralClosure (Subring.closure (Set.range f)) E).toSubring := by
    rw [← iInf_valuationSubring_superset]
    rw [Subring.mem_iInf]
    rintro ⟨V, hV⟩
    exact hmem V hV x
  obtain ⟨p, hp, hpx⟩ := (hx : IsIntegral _ (x : E))
  let φ : O.comap (algebraMap F₀ K) →+* Subring.closure (Set.range f) :=
    f.codRestrict _ fun a => Subring.subset_closure ⟨a, rfl⟩
  have hφ : Function.Surjective φ := by
    rintro ⟨y, hy⟩
    rw [h_mem_1736] at hy
    obtain ⟨a, rfl⟩ := hy
    exact ⟨a, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ :=
    Polynomial.lifts_and_degree_eq_and_monic (Polynomial.lifts_iff_coeff_lifts p |>.2
      fun n => hφ _) hp
  refine ⟨q, hqm, ?_⟩
  apply Subtype.val_injective
  rw [ZeroMemClass.coe_zero, ← hpx, ← hq, Polynomial.eval₂_map]
  exact Polynomial.hom_eval₂ q _ (O.comap (algebraMap E K)).subtype x

private theorem discrete_comap_of_finite_extension [CharZero F₀] (E : IntermediateField F₀ K)
    (O : ValuationSubring K) [FiniteDimensional F₀ E]
    (h_loc_6526 : IsDiscreteValuationRing (O.comap (algebraMap F₀ K))) :
    letI := (valuation_subring_base_inclusion E O).toAlgebra
    Algebra.IsIntegral (O.comap (algebraMap F₀ K)) (O.comap (algebraMap E K)) →
    Module.Finite (O.comap (algebraMap F₀ K)) (O.comap (algebraMap E K)) ∧
      Module.Free (O.comap (algebraMap F₀ K)) (O.comap (algebraMap E K)) ∧
      Module.finrank (O.comap (algebraMap F₀ K)) (O.comap (algebraMap E K)) =
        Module.finrank F₀ E ∧
      IsLocalHom (algebraMap (O.comap (algebraMap F₀ K)) (O.comap (algebraMap E K))) ∧
      FaithfulSMul (O.comap (algebraMap F₀ K)) (O.comap (algebraMap E K)) := by
  intro hint
  let _ : Algebra (O.comap (algebraMap F₀ K)) (O.comap (algebraMap E K)) :=
    (valuation_subring_base_inclusion E O).toAlgebra
  have : IsScalarTower (O.comap (algebraMap F₀ K)) F₀ E :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (O.comap (algebraMap F₀ K)) (O.comap (algebraMap E K)) E :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hic : IsIntegralClosure (O.comap (algebraMap E K)) (O.comap (algebraMap F₀ K)) E := by
    refine ⟨Subtype.val_injective, fun {x} => ⟨fun hx => ?_, ?_⟩⟩
    · obtain ⟨p, projection_intertwines_matrix, hp⟩ := hx
      let φ : O.comap (algebraMap F₀ K) →+* O :=
        ((algebraMap F₀ K).comp (O.comap (algebraMap F₀ K)).subtype).codRestrict _ fun a => a.2
      have hint' : IsIntegral O (algebraMap E K x) := by
        refine ⟨p.map φ, projection_intertwines_matrix.map φ, ?_⟩
        rw [Polynomial.eval₂_map]
        have := congrArg (algebraMap E K) hp
        rw [Polynomial.hom_eval₂, map_zero] at this
        convert this using 2
        exact RingHom.ext fun _ => rfl
      obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint'
      refine ⟨⟨x, ?_⟩, rfl⟩
      change algebraMap E K x ∈ O
      rw [← hy]
      exact y.2
    · rintro ⟨y, rfl⟩
      exact (hint.isIntegral y).algebraMap
  have hinj : Function.Injective (algebraMap (O.comap (algebraMap F₀ K)) E) :=
    fun a b hab => Subtype.ext ((algebraMap F₀ E).injective hab)
  have : Module.IsTorsionFree (O.comap (algebraMap F₀ K)) E :=
    Module.isTorsionFree_iff_algebraMap_injective.2 hinj
  refine ⟨IsIntegralClosure.finite (O.comap (algebraMap F₀ K)) F₀ E _,
    IsIntegralClosure.module_free (O.comap (algebraMap F₀ K)) F₀ E _,
    IsIntegralClosure.rank (O.comap (algebraMap F₀ K)) F₀ E _, ?_, ?_⟩
  · refine ⟨fun a ha => ?_⟩
    obtain ⟨b, hb⟩ := ha.exists_right_inv
    have hb' : (algebraMap F₀ K (a : F₀)) * algebraMap E K (b : E) = 1 := by
      have := congrArg (fun z : O.comap (algebraMap E K) => algebraMap E K (z : E)) hb
      simp only [MulMemClass.coe_mul, map_mul, OneMemClass.coe_one, map_one] at this; exact this
    have ha0 : (a : F₀) ≠ 0 := fun h => zero_ne_one (by rwa [h, map_zero, zero_mul] at hb')
    refine isUnit_iff_exists_inv.2 ⟨⟨(a : F₀)⁻¹, ?_⟩, Subtype.ext (mul_inv_cancel₀ ha0)⟩
    change algebraMap F₀ K (a : F₀)⁻¹ ∈ O
    rw [map_inv₀, inv_eq_of_mul_eq_one_right hb']
    exact b.2
  · rw [faithfulSMul_iff_algebraMap_injective]
    exact fun a b hab => Subtype.ext ((algebraMap F₀ E).injective
      (congrArg (fun z : O.comap (algebraMap E K) => (z : E)) hab))

end PoleBoundData

private theorem valuation_comap_adjoin {F₀ K : Type} [Field F₀] [Field K] [Algebra F₀ K]
    (E : IntermediateField F₀ K) (O : ValuationSubring K) (S : Set (O.comap (algebraMap E K))) :
    letI := (valuation_subring_base_inclusion E O).toAlgebra
    ∀ x ∈ Algebra.adjoin (O.comap (algebraMap F₀ K)) S,
      algebraMap E K (x : E) ∈ Subring.closure
        (Set.range (fun a : O.comap (algebraMap F₀ K) => algebraMap F₀ K (a : F₀)) ∪
          (fun s : O.comap (algebraMap E K) => algebraMap E K (s : E)) '' S) := by
  let := (valuation_subring_base_inclusion E O).toAlgebra
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact Subring.subset_closure (Or.inr ⟨x, hx, rfl⟩)
  | algebraMap a =>
    refine Subring.subset_closure (Or.inl ⟨a, ?_⟩)
    change algebraMap F₀ K a = algebraMap E K (algebraMap F₀ E a)
    rw [← IsScalarTower.algebraMap_apply]
  | add x y _ _ hx hy =>
    change algebraMap E K ((x : E) + (y : E)) ∈ _
    rw [map_add]
    exact Subring.add_mem _ hx hy
  | mul x y _ _ hx hy =>
    change algebraMap E K ((x : E) * (y : E)) ∈ _
    rw [map_mul]
    exact Subring.mul_mem _ hx hy

theorem valuation_center_property : valuation_field_compatibility := by
  intro hU hD hH L' K _ _ _ _ l hl F M O h_le_5627 h_loc_6526 h_arg_7099 exists_weighted_homogeneous_monic_relation h_loc_23345 h_arg_10835
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap L' F).injective
  set E : IntermediateField F K := IntermediateField.extendScalars h_le_5627 with hE
  have hrank : IntermediateField.relfinrank F M = Module.finrank F E :=
    IntermediateField.relfinrank_eq_finrank_of_le h_le_5627
  have : FiniteDimensional F E := by
    apply Module.finite_of_finrank_pos
    rw [← hrank]
    exact Nat.pos_of_ne_zero fun h0 => exists_weighted_homogeneous_monic_relation (h0 ▸ dvd_zero l)
  obtain ⟨h_arg_12260, h_arg_1592⟩ := henselian_discrete_extension_criterion hD hH E O h_loc_6526 h_arg_7099
  have hint := henselian_comap_of_finite_extension hU E O h_loc_6526 h_arg_7099
  let := (valuation_subring_base_inclusion E O).toAlgebra
  obtain ⟨hfin, hme_109, hfr, hloc, h_loc_9240⟩ := discrete_comap_of_finite_extension E O h_loc_6526 hint
  have h_loc_10252 : ((l : ℕ) : O.comap (algebraMap F K)) ∈
      IsLocalRing.maximalIdeal (O.comap (algebraMap F K)) := by
    refine (IsLocalRing.mem_maximalIdeal _).2 fun hu => h_arg_10835 ?_
    obtain ⟨v, wed_100⟩ := hu.exists_right_inv
    have h1 : (l : K) * ((v : F) : K) = 1 := by
      simpa using congrArg (fun z : O.comap (algebraMap F K) => ((z : F) : K)) wed_100
    exact inv_eq_of_mul_eq_one_right h1 ▸ v.2
  have hn : ¬ l ∣ Module.finrank (O.comap (algebraMap F K)) (O.comap (algebraMap E K)) := by
    rw [hfr, ← hrank]
    exact exists_weighted_homogeneous_monic_relation
  obtain ⟨h, ω, ϖ, w, π, e, h_monic_17, scaled_root_bound, has_deriv_at_radial_eval, uniformizer_ne_zero_1, he, heq, hw, h_lt_62, htop⟩ :=
    exists_tame_extension_generators (A := O.comap (algebraMap F K)) (B := O.comap (algebraMap E K)) l hl h_loc_10252 hn
  set ι : O.comap (algebraMap E K) →+* K :=
    (algebraMap E K).comp ((O.comap (algebraMap E K)).subtype) with hι
  have h_loc_17866 : ∀ b : O.comap (algebraMap E K), ι b ∈ O := fun b => b.2
  have h_inj_60 : Function.Injective ι := fun x y hxy =>
    Subtype.val_injective ((algebraMap E K).injective hxy)
  have hcomp : ι.comp (algebraMap (O.comap (algebraMap F K)) (O.comap (algebraMap E K))) =
      (algebraMap F K).comp (algebraMap (O.comap (algebraMap F K)) F) := by
    ext a
    change algebraMap E K (algebraMap F E a) = algebraMap F K a
    rw [← IsScalarTower.algebraMap_apply]
  have h_loc_21108 : ∀ (p : (O.comap (algebraMap F K))[X]) (x : O.comap (algebraMap E K)),
      aeval (ι x) (p.map (algebraMap (O.comap (algebraMap F K)) F)) = ι (aeval x p) := by
    intro p x
    rw [aeval_def, eval₂_map, aeval_def, hom_eval₂, hcomp]
  have hunit : ∀ u : O.comap (algebraMap E K), IsUnit u → ι u ≠ 0 ∧ (ι u)⁻¹ ∈ O := by
    rintro _ ⟨u, rfl⟩
    have h1 : ι u * ι ↑u⁻¹ = 1 := by rw [← map_mul, u.mul_inv, map_one]
    have h0 : ι u ≠ 0 := left_ne_zero_of_mul_eq_one h1
    exact ⟨h0, by rw [inv_eq_of_mul_eq_one_right h1]; exact h_loc_17866 _⟩
  have hsub := valuation_comap_adjoin E O
  refine ⟨h.map (algebraMap (O.comap (algebraMap F K)) F), ι ω, ι ϖ, ι w,
    algebraMap (O.comap (algebraMap F K)) F π, e, h_monic_17.map _,
    fun i => ?_, h_loc_17866 ω, ?_, ?_, ?_, π.2, ?_, h_loc_17866 ϖ, he, ?_, ?_, ?_,
    ?_⟩
  · rw [coeff_map]; exact (h.coeff i).2
  · rw [h_loc_21108, scaled_root_bound, map_zero]
  · rw [derivative_map, h_loc_21108]; exact (hunit _ has_deriv_at_radial_eval).1
  · rw [derivative_map, h_loc_21108]; exact (hunit _ has_deriv_at_radial_eval).2
  · exact fun h0 => uniformizer_ne_zero_1 (Subtype.val_injective h0)
  · rw [← map_pow, heq, map_mul]
    congr 1
  · exact (hunit _ hw).2
  · have := hsub {ω} w h_lt_62
    rwa [Set.image_singleton] at this
  · intro u h_mem_1160 h_mem_540
    have h_mem_758 : u ∈ E := h_mem_1160
    have := hsub {ω, ϖ} ⟨⟨u, h_mem_758⟩, h_mem_540⟩ (htop ▸ Algebra.mem_top)
    rwa [Set.image_pair] at this

end w_arith.AbelianHeights_1

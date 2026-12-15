import P.IdealBoundOfProjectiveGenerators_M03505

noncomputable section

open NumberField
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.uniform_extension_property
open Genus_1 Genus_1.OppositeUnipotentFactorization CartierDivisor

private theorem map_comp_1 {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g : ℕ}
    (C : FixedPairDecomposition R g) (φ : R →+* R') (ψ : R' →+* R'') : C.map (ψ.comp φ) = (C.map φ).map ψ := by
  simp only [FixedPairDecomposition.map]
  congr 1

private def finite_place_subring {F : Type} [Field F] [NumberField F] (w : FinitePlace F) : Subring F where
  carrier := {a | w a ≤ 1}
  mul_mem' {a b} ha hb := by
    change w a ≤ 1 at ha
    change w b ≤ 1 at hb
    change w (a * b) ≤ 1
    rw [map_mul]
    nlinarith [apply_nonneg w a, apply_nonneg w b]
  one_mem' := by simp
  add_mem' {a b} ha hb := (w.add_le a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by
    change w (-a) ≤ 1
    rw [map_neg_eq_map]
    exact ha

private theorem is_unit_of_finite_place_eq_one {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (a : finite_place_subring w)
    (ha : w (a : F) = 1) : IsUnit a := by
  have h0 : (a : F) ≠ 0 := by
    intro h
    rw [h, map_zero] at ha
    exact zero_ne_one ha
  have hinv : (a : F)⁻¹ ∈ finite_place_subring w := by
    change w (a : F)⁻¹ ≤ 1
    rw [map_inv₀, ha, inv_one]
  have h : a * ⟨_, hinv⟩ = 1 := Subtype.ext (mul_inv_cancel₀ h0)
  exact ⟨⟨a, ⟨_, hinv⟩, h, (mul_comm _ _).trans h⟩, rfl⟩

section zilber_pink_height_condition_1

private lemma ring_mem_span_of_mul_closed {R : Type} [CommRing R] {g : ℕ} (C : FixedPairDecomposition R g) (bounded_field_representation_one : C.f 0 = 1)
    (hmul : ∀ i j, C.f i * C.f j ∈ Submodule.span R (Set.range C.f)) {y : R⸨X⸩} (hy : y ∈ C.ring) :
    y ∈ Submodule.span R (Set.range C.f) := by
  have hleft : ∀ i, ∀ z ∈ Submodule.span R (Set.range C.f), C.f i * z ∈ Submodule.span R (Set.range C.f) := by
    intro i z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, rfl⟩ := hz
      exact hmul i j
    | zero => simp
    | add z z' _ _ hz hz' =>
      rw [mul_add]
      exact Submodule.add_mem _ hz hz'
    | smul r z _ hz =>
      rw [laurent_series_smul_eq_mul, mul_left_comm, ← laurent_series_smul_eq_mul]
      exact Submodule.smul_mem _ _ hz
  have hclosed : ∀ x ∈ Submodule.span R (Set.range C.f), ∀ z ∈ Submodule.span R (Set.range C.f),
      x * z ∈ Submodule.span R (Set.range C.f) := by
    intro x hx z hz
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hleft i z hz
    | zero => simp
    | add x x' _ _ hx hx' =>
      rw [add_mul]
      exact Submodule.add_mem _ hx hx'
    | smul r x _ hx =>
      rw [laurent_series_smul_eq_mul, mul_assoc, ← laurent_series_smul_eq_mul]
      exact Submodule.smul_mem _ _ hx
  induction hy using Algebra.adjoin_induction with
  | mem x hx => exact Submodule.subset_span hx
  | algebraMap r =>
    rw [← mul_one (algebraMap R R⸨X⸩ r), ← laurent_series_smul_eq_mul, ← bounded_field_representation_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  | add x z _ _ hx hz => exact Submodule.add_mem _ hx hz
  | mul x z _ _ hx hz => exact hclosed x hx z hz

private lemma order_and_leading_coeff {K : Type} [Field K] {y : K⸨X⸩} {n : ℤ} (hlt : ∀ m < n, y.coeff m = 0)
    (hn : y.coeff n ≠ 0) : y.order = n := by
  have hy : y ≠ 0 := by
    rintro rfl
    exact hn rfl
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hn) (not_lt.mp fun h => ?_)
  exact HahnSeries.coeff_order_eq_zero.not.mpr hy (hlt _ h)

variable {F : Type} [Field F] (O : Subring F)

private lemma algebra_map_eq_single_zero_2 (r : O) : algebraMap O F⸨X⸩ r = HahnSeries.single 0 (r : F) := by
  rw [HahnSeries.algebraMap_apply']
  ext n
  simp [PowerSeries.algebraMap_apply, HahnSeries.coeff_single]
  rfl

local instance : @IsScalarTower O F F⸨X⸩ _ (Algebra.toSMul : SMul F F⸨X⸩) (Algebra.toSMul : SMul O F⸨X⸩) :=
  IsScalarTower.of_algebraMap_eq (R := O) (S := F) (A := F⸨X⸩) fun r => by rw [algebra_map_eq_single_zero_2, algebra_map_eq_single_zero_3]; rfl

private def exists_adjoin_lift : O⸨X⸩ →ₐ[O] F⸨X⸩ where
  toFun x := x.map O.subtype
  map_one' := by
    ext n
    by_cases hn : n = 0 <;> simp [HahnSeries.coeff_one, hn]
  map_mul' _ _ := HahnSeries.map_mul (f := (O.subtype : O →+* F).toNonUnitalRingHom)
  map_zero' := by
    ext n
    simp
  map_add' _ _ := by
    ext n
    simp
  commutes' r := by
    rw [algebra_map_eq_single_zero_2, algebra_map_eq_single_zero_3]
    ext n
    by_cases hn : n = 0 <;> simp [hn]

private lemma adjoin_lift_injective : Function.Injective (exists_adjoin_lift O) := fun x y h => by
  ext n
  exact congrArg (fun z : F⸨X⸩ => z.coeff n) h

private lemma laurent_lift_smul (r : O) (x : O⸨X⸩) : exists_adjoin_lift O (r • x) = (r : F) • exists_adjoin_lift O x := by
  ext n
  change ((r • x).coeff n : F) = (r : F) • ((x.coeff n : O) : F)
  simp

private lemma lift_mem_span {f : ℕ → O⸨X⸩} {x : O⸨X⸩} (hx : x ∈ Submodule.span O (Set.range f)) :
    exists_adjoin_lift O x ∈ Submodule.span F (Set.range fun j => exists_adjoin_lift O (f j)) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    exact Submodule.subset_span ⟨j, rfl⟩
  | zero => simp
  | add y z _ _ hy hz =>
    rw [map_add]
    exact Submodule.add_mem _ hy hz
  | smul r y _ hy =>
    rw [laurent_lift_smul]
    exact Submodule.smul_mem _ _ hy

variable {O} {g : ℕ} (D : FixedPairDecomposition O g)

private lemma mem_span_of_mem_mapped_ring (hD : D.theta_value_entry_nonvanishing) {y : F⸨X⸩} (hy : y ∈ (D.map O.subtype).ring) :
    y ∈ Submodule.span F (Set.range (D.map O.subtype).f) := by
  refine ring_mem_span_of_mul_closed _ ?_ (fun i j => ?_) hy
  · change exists_adjoin_lift O (D.f 0) = 1
    rw [hD.one, map_one]
  · have h := lift_mem_span O (hD.mul i j)
    rw [map_mul] at h
    exact h

private lemma mem_map_ring_of_mem_ring_map {y : F⸨X⸩} (hy : y ∈ D.ring.map (exists_adjoin_lift O)) : y ∈ (D.map O.subtype).ring := by
  obtain ⟨z, hz, rfl⟩ := Subalgebra.mem_map.mp hy
  clear hy
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact Algebra.subset_adjoin ⟨j, rfl⟩
  | algebraMap r =>
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply O F F⸨X⸩]
    exact Subalgebra.algebraMap_mem _ _
  | add x z _ _ hx hz =>
    rw [map_add]
    exact add_mem hx hz
  | mul x z _ _ hx hz =>
    rw [map_mul]
    exact mul_mem hx hz

private lemma mem_mapped_ring_iff_coeff (hD : D.theta_value_entry_nonvanishing) {y : F⸨X⸩} (hy : y ∈ (D.map O.subtype).ring) :
    y ∈ D.ring.map (exists_adjoin_lift O) ↔ ∀ n, y.coeff n ∈ O := by
  constructor
  · rintro h n
    obtain ⟨z, -, rfl⟩ := Subalgebra.mem_map.mp h
    exact (z.coeff n).2
  · intro hint
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (mem_span_of_mem_mapped_ring D hD hy)
    have hc : ∀ j ∉ D.card_mul_error_le, (c.sum fun i a => a • (D.map O.subtype).f i).coeff (-(j : ℤ)) = c j := by
      intro j hj
      rw [Finsupp.sum, HahnSeries.coeff_sum, Finset.sum_eq_single j]
      · change c j • ((D.f j).coeff (-(j : ℤ)) : F) = c j
        simp [hD.exists_optimal_coeff_minor j hj j hj]
      · intro i _ hij
        change c i • ((D.f i).coeff (-(j : ℤ)) : F) = 0
        by_cases hi : i ∈ D.card_mul_error_le
        · rw [hD.zero i hi]
          simp
        · simp [hD.exists_optimal_coeff_minor i hi j hj, Ne.symm hij]
      · intro hj'
        simp [Finsupp.notMem_support_iff.mp hj']
    rw [Finsupp.sum]
    refine Subalgebra.sum_mem _ fun i _ => ?_
    by_cases hi : i ∈ D.card_mul_error_le
    · change c i • exists_adjoin_lift O (D.f i) ∈ _
      rw [hD.zero i hi, map_zero, smul_zero]
      exact zero_mem _
    · have hci : c i ∈ O := hc i hi ▸ hint _
      refine Subalgebra.mem_map.mpr ⟨(⟨c i, hci⟩ : O) • D.f i,
        smul_mem_subalgebra _ _ (Algebra.subset_adjoin ⟨i, rfl⟩), ?_⟩
      rw [laurent_lift_smul]
      rfl

private lemma laurent_equiv_valuation_ring_bound (A : Subalgebra F F⸨X⸩) (w : AbsoluteValue F ℝ) (μ : Fˣ)
    (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩) (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hD : D.theta_value_entry_nonvanishing) (hΦ : has_unit_multiplier μ Φ)
    (hA : A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) = (D.map O.subtype).ring) (eval2_smul_of_is_homogeneous : Algebra.Smooth O D.ring) :
    laurent_embedding_bound_2 g w ((Φ : F⸨X⸩ →ₐ[F] F⸨X⸩).comp A.val) (μ : F)
      ((D.ring.map (exists_adjoin_lift O)).comap (((Φ : F⸨X⸩ →ₐ[F] F⸨X⸩).comp A.val).restrictScalars O)) := by
  let ι : A →ₐ[F] F⸨X⸩ := (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩).comp A.val
  have hι : Function.Injective ι := Φ.injective.comp Subtype.val_injective
  let P : Subalgebra O F⸨X⸩ := D.ring.map (exists_adjoin_lift O)
  let B : Subalgebra O A := P.comap (ι.restrictScalars O)
  have hAD : ∀ y, y ∈ (D.map O.subtype).ring ↔ ∃ a : A, ι a = y := by
    intro y
    rw [← hA, Subalgebra.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a, a.2, rfl⟩
  have hB : ∀ a : A, a ∈ B ↔ ι a ∈ P := fun a => Iff.rfl
  change laurent_embedding_bound_2 g w ι (μ : F) B
  refine ⟨⟨μ.ne_zero, fun f => ?_, fun k hk => ?_⟩, hO, fun f => ?_, ?_, ?_⟩
  · by_cases hf : (f : F⸨X⸩) = 0
    · have h0 : ι f = 0 := by
        change Φ f = 0
        rw [hf, map_zero]
      simp [h0, hf]
    · have h := hΦ (f : F⸨X⸩).order f (fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm)
      have hlead : (f : F⸨X⸩).coeff (f : F⸨X⸩).order ≠ 0 := HahnSeries.coeff_order_eq_zero.not.mpr hf
      have h_loc_11950 : (ι f).order = (f : F⸨X⸩).order :=
        order_and_leading_coeff (y := Φ f) h.1 (by rw [h.2]; exact mul_ne_zero (Units.ne_zero _) hlead)
      refine ⟨h_loc_11950, ?_⟩
      rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, h_loc_11950]
      change (Φ f).coeff _ = _
      rw [h.2, Units.val_zpow_eq_zpow_val, Algebra.algebraMap_self, RingHom.id_apply]
  · have h_lt_130 : k ∉ D.card_mul_error_le := fun hk' => by
      have := (hD.range k hk').2
      have := hk.1
      omega
    have hlt : ∀ n : ℤ, n < -(k : ℤ) → ((D.map O.subtype).f k).coeff n = 0 := by
      intro n hn
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨(-n).toNat, by omega⟩
      have hm : m ∉ D.card_mul_error_le := fun h => by
        have := (hD.range m h).2
        have := hk.1
        omega
      change (((D.f k).coeff (-(m : ℤ)) : O) : F) = 0
      rw [hD.exists_optimal_coeff_minor k h_lt_130 m hm]
      split_ifs with uniform_intermediate_valuation_condition_1
      · omega
      · rfl
    have val_151 : ((D.map O.subtype).f k).coeff (-(k : ℤ)) = 1 := by
      change (((D.f k).coeff (-(k : ℤ)) : O) : F) = 1
      simp [hD.exists_optimal_coeff_minor k h_lt_130 k h_lt_130]
    have h_loc_10525 : ((D.map O.subtype).f k).order = -(k : ℤ) :=
      order_and_leading_coeff hlt (by rw [val_151]; exact one_ne_zero)
    refine ⟨(D.map O.subtype).f k, Submodule.subset_span ?_, h_loc_10525, ?_, fun n => (hO _).mp ((D.f k).coeff n).2⟩
    · exact (hAD _).mp (Algebra.subset_adjoin ⟨k, rfl⟩)
    · rw [HahnSeries.leadingCoeff_eq, h_loc_10525, val_151]
  · rw [hB, mem_mapped_ring_iff_coeff D hD ((hAD _).mpr ⟨f, rfl⟩)]
    exact forall_congr' fun n => hO _
  · have key : ∀ y ∈ Submodule.span F (Set.range (D.map O.subtype).f),
        ∃ a ∈ Submodule.span F (B : Set A), ι a = y := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨j, rfl⟩ := hy
        obtain ⟨b, hb⟩ := (hAD _).mp (Algebra.subset_adjoin ⟨j, rfl⟩ :
          (D.map O.subtype).f j ∈ (D.map O.subtype).ring)
        refine ⟨b, Submodule.subset_span ((hB b).mpr ?_), hb⟩
        rw [hb]
        exact Subalgebra.mem_map.mpr ⟨D.f j, Algebra.subset_adjoin ⟨j, rfl⟩, rfl⟩
      | zero => exact ⟨0, zero_mem _, map_zero ι⟩
      | add y z _ _ hy hz =>
        obtain ⟨a, ha, rfl⟩ := hy
        obtain ⟨b, hb, rfl⟩ := hz
        exact ⟨a + b, add_mem ha hb, map_add ι a b⟩
      | smul c y _ hy =>
        obtain ⟨a, ha, rfl⟩ := hy
        refine ⟨c • a, Submodule.smul_mem _ c ha, ?_⟩
        rw [Algebra.smul_def, map_mul, AlgHom.commutes, ← laurent_series_smul_eq_mul]
    rw [eq_top_iff]
    rintro a -
    obtain ⟨a', ha', he⟩ := key (ι a) (mem_span_of_mem_mapped_ring D hD ((hAD _).mpr ⟨a, rfl⟩))
    rwa [hι he] at ha'
  · have hP : B.map (ι.restrictScalars O) = P := by
      ext y
      constructor
      · intro hy
        obtain ⟨b, hb, rfl⟩ := Subalgebra.mem_map.mp hy
        exact hb
      · intro hy
        obtain ⟨a, rfl⟩ := (hAD y).mp (mem_map_ring_of_mem_ring_map D hy)
        exact Subalgebra.mem_map.mpr ⟨a, hy, rfl⟩
    let e₁ : D.ring ≃ₐ[O] P := Subalgebra.equivMapOfInjective D.ring (exists_adjoin_lift O) (adjoin_lift_injective O)
    let e₂ : B ≃ₐ[O] B.map (ι.restrictScalars O) := Subalgebra.equivMapOfInjective B _ hι
    exact Algebra.Smooth.of_equiv ((e₁.trans (Subalgebra.equivOfEq _ _ hP.symm)).trans e₂.symm)


private lemma laurent_equiv_image_family_bound (core_identity_2 : absolute_polynomial_bound) (A : Subalgebra F F⸨X⸩) (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩) (T : Set A)
    (hD : D.theta_value_entry_nonvanishing) (hA : A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) = (D.map O.subtype).ring)
    (hT : (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩).comp A.val '' T = (D.map O.subtype).f '' Set.Iic (4 * g + 1)) :
    Algebra.adjoin O T = (D.ring.map (exists_adjoin_lift O)).comap (((Φ : F⸨X⸩ →ₐ[F] F⸨X⸩).comp A.val).restrictScalars O) := by
  let ι : A →ₐ[F] F⸨X⸩ := (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩).comp A.val
  have hι : Function.Injective (ι.restrictScalars O) := Φ.injective.comp Subtype.val_injective
  have hP : D.ring.map (exists_adjoin_lift O) = Algebra.adjoin O ((D.map O.subtype).f '' Set.Iic (4 * g + 1)) := by
    rw [(core_identity_2 O g D hD).2.2.2.1, AlgHom.map_adjoin, Set.image_image]
    rfl
  have hrange : ∀ y ∈ D.ring.map (exists_adjoin_lift O), ∃ a : A, ι a = y := by
    intro y hy
    have hy' : y ∈ A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) := hA ▸ mem_map_ring_of_mem_ring_map D hy
    obtain ⟨a, ha, rfl⟩ := Subalgebra.mem_map.mp hy'
    exact ⟨⟨a, ha⟩, rfl⟩
  apply Subalgebra.map_injective hι
  rw [AlgHom.map_adjoin, AlgHom.coe_restrictScalars', hT, ← hP]
  ext y
  constructor
  · intro hy
    obtain ⟨a, rfl⟩ := hrange y hy
    exact Subalgebra.mem_map.mpr ⟨a, hy, rfl⟩
  · intro hy
    obtain ⟨b, hb, rfl⟩ := Subalgebra.mem_map.mp hy
    exact hb

private lemma normalized_gap_basis_height_estimate (finite_index_bound_5 : PolynomialHeights_1.global_abs_value_bound) (core_identity_2 : absolute_polynomial_bound)
    (A : Subalgebra F F⸨X⸩) (w : AbsoluteValue F ℝ) (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩) (T : Set A) (hg : 0 < g)
    (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (h_loc_18716 : w (small g) = 1) (hD : D.theta_value_entry_nonvanishing)
    (h_le_849 : D.pair_decomposition_condition (fun _ : Unit => 1)) (hΦ : has_unit_multiplier 1 Φ)
    (hA : A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) = (D.map O.subtype).ring)
    (hT : (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩).comp A.val '' T = (D.map O.subtype).f '' Set.Iic (4 * g + 1)) :
    laurent_embedding_bound_2 g w ((Φ : F⸨X⸩ →ₐ[F] F⸨X⸩).comp A.val) 1 (Algebra.adjoin O T) := by
  have com_102 : ∀ x : F, x ∈ O ∨ x⁻¹ ∈ O := by
    intro x
    rw [hO, hO, map_inv₀]
    rcases le_total (w x) 1 with h | h
    · exact Or.inl h
    · exact Or.inr (inv_le_one_of_one_le₀ h)
  obtain ⟨V, hV⟩ : ∃ V : ValuationSubring F, V.toSubring = O := ⟨{ O with mem_or_inv_mem' := com_102 }, rfl⟩
  have : IsIntegrallyClosed O := by
    rw [← hV]
    infer_instance
  have hunit : IsUnit (small g : O) := by
    have eva_108 : ((small g : ℕ) : F) ≠ 0 := fun h => by
      rw [h, map_zero] at h_loc_18716
      exact zero_ne_one h_loc_18716
    refine isUnit_iff_exists_inv.mpr ⟨⟨((small g : ℕ) : F)⁻¹, (hO _).mpr ?_⟩, Subtype.ext ?_⟩
    · rw [map_inv₀, h_loc_18716, inv_one]
    · simp [eva_108]
  have h := laurent_equiv_valuation_ring_bound D A w 1 Φ hO hD hΦ hA (finite_index_bound_5 O g D hg hunit hD h_le_849)
  rw [Units.val_one] at h
  rwa [laurent_equiv_image_family_bound D core_identity_2 A Φ T hD hA hT]

end zilber_pink_height_condition_1

theorem number_field_ideal_bound_5 : number_field_ideal_bound_17 := by
  intro cells finite_index_bound_5 F _ _ g A hg hA
  classical
  obtain ⟨C, Φ, h_loc_14091, -, h_le_1542, h_loc_18780, hΦ, hAC, -⟩ := cells.natural_index_condition_1 F g A hg hA
  set S : Subring F := Subring.closure (insert ((small g : F)⁻¹)
    ((fun p : ℕ × ℤ => C.c p.1 p.2) '' (bounded_standard_monomials g : Set (ℕ × ℤ)))) with hS
  have h_loc_10651 : (small g : F) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos _).ne'
  have h_loc_12288 : IsUnit (small g : S) := by
    have hmem : (small g : F)⁻¹ ∈ S := Subring.subset_closure (Set.mem_insert _ _)
    have h : (small g : S) * ⟨_, hmem⟩ = 1 := Subtype.ext (by simp [h_loc_10651])
    exact ⟨⟨_, ⟨_, hmem⟩, h, (mul_comm _ _).trans h⟩, rfl⟩
  have hcoeff : ∀ j w, C.c j w ∈ S :=
    (cells.specializes_to_endomorphism_polynomial.generate F S g C hg h_loc_12288 h_loc_14091).2 h_le_1542
      (fun p hp => Subring.subset_closure (Set.mem_insert_of_mem _ ⟨p, hp, rfl⟩))
  obtain ⟨C₀, h_loc_21256, h_loc_131, -, -⟩ := (cells.specializes_to_endomorphism_polynomial.core_identity_2 F g C h_loc_14091).2.2.2.2.2.2 S S.subtype
    Subtype.val_injective (fun j w => ⟨⟨_, hcoeff j w⟩, rfl⟩)
  obtain ⟨r, δ, hδ⟩ := cells.natural_bound_2 S g C₀ hg h_loc_12288 h_loc_21256
  obtain ⟨l, hl⟩ : ∃ l, ((δ l : S) : F) ≠ 0 := by
    let ρ := algebraMap F (AlgebraicClosure F)
    have hic : IsIntegrallyClosed (C.map ρ).ring := (h_loc_18780 _ ρ).mp ⟨(), by simp⟩
    have h := hδ (AlgebraicClosure F) (ρ.comp S.subtype)
    rw [map_comp_1, h_loc_131] at h
    obtain ⟨l, hl⟩ := h.mpr hic
    refine ⟨l, fun h0 => hl ?_⟩
    simp [h0]
  have hpre : ∀ l, Φ.symm (C.f l) ∈ A := by
    intro l
    have h : C.f l ∈ A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) := hAC ▸ Algebra.subset_adjoin ⟨l, rfl⟩
    obtain ⟨a, ha, he⟩ := Subalgebra.mem_map.mp h
    have lie_bracket_eq_zero_of_ne : Φ.symm (C.f l) = a := by
      rw [← he]
      exact Φ.symm_apply_apply a
    exact lie_bracket_eq_zero_of_ne ▸ ha
  let T : Finset A := (Finset.Iic (4 * g + 1)).image fun l => ⟨Φ.symm (C.f l), hpre l⟩
  have h_loc_19158 : (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩).comp A.val '' (T : Set A) = C.f '' Set.Iic (4 * g + 1) := by
    rw [Finset.coe_image, Set.image_image, Finset.coe_Iic]
    exact Set.image_congr fun l _ => Φ.apply_symm_apply (C.f l)
  have h_mem_1883 : Algebra.adjoin F (T : Set A) = ⊤ := by
    apply Subalgebra.map_injective (f := (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩).comp A.val)
      (Φ.injective.comp Subtype.val_injective)
    rw [AlgHom.map_adjoin, h_loc_19158, ← (cells.specializes_to_endomorphism_polynomial.core_identity_2 F g C h_loc_14091).2.2.2.1, ← hAC, Algebra.map_top,
      AlgHom.range_comp, Subalgebra.range_val]
  set Z : Set F := ({(small g : F), ((δ l : S) : F)} ∪
    (fun p : ℕ × ℤ => C.c p.1 p.2) '' (bounded_standard_monomials g : Set (ℕ × ℤ))) \ {0} with int_109
  have h_finite_104 : Z.Finite :=
    ((Set.toFinite _).union ((bounded_standard_monomials g).finite_toSet.image _)).subset Set.sdiff_subset
  refine ⟨T, h_mem_1883, Filter.eventually_cofinite.2
    ((h_finite_104.biUnion fun x hx => FinitePlace.hasFiniteMulSupport (K := F) hx.2).subset ?_)⟩
  intro w hw
  by_contra hout
  apply hw
  simp only [Set.mem_iUnion, Function.mem_mulSupport, not_exists, not_not] at hout
  have bounded_field_representation_one : ∀ x : F, x ≠ 0 → (x = (small g : F) ∨ x = ((δ l : S) : F) ∨
      x ∈ (fun p : ℕ × ℤ => C.c p.1 p.2) '' (bounded_standard_monomials g : Set (ℕ × ℤ))) → w x = 1 := by
    intro x hx0 hx
    refine hout x ⟨?_, hx0⟩
    rcases hx with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have h_loc_15931 : w (small g : F) = 1 := bounded_field_representation_one _ h_loc_10651 (Or.inl rfl)
  have h_loc_19740 : w ((δ l : S) : F) = 1 := bounded_field_representation_one _ hl (Or.inr (Or.inl rfl))
  have h_mem_2040 : S ≤ finite_place_subring w := by
    rw [hS, Subring.closure_le]
    rintro x (rfl | ⟨p, hp, rfl⟩)
    · change w (small g : F)⁻¹ ≤ 1
      rw [map_inv₀, h_loc_15931, inv_one]
    · change w (C.c p.1 p.2) ≤ 1
      by_cases h0 : C.c p.1 p.2 = 0
      · simp [h0]
      · exact (bounded_field_representation_one _ h0 (Or.inr (Or.inr ⟨p, hp, rfl⟩))).le
  set j := Subring.inclusion h_mem_2040 with hj
  have hsub : (finite_place_subring w).subtype.comp j = S.subtype := by
    ext x
    rfl
  have hD := (cells.specializes_to_endomorphism_polynomial.core_identity_2 S g C₀ h_loc_21256).2.2.2.2.2.1 (finite_place_subring w) j
  have h_le_1179 : (C₀.map j).map (finite_place_subring w).subtype = C := by
    rw [← map_comp_1, hsub, h_loc_131]
  refine ⟨_, finite_place_subring w, normalized_gap_basis_height_estimate (C₀.map j) finite_index_bound_5 cells.specializes_to_endomorphism_polynomial.core_identity_2 A w.1 Φ T hg
    (fun a => Iff.rfl) h_loc_15931 hD.1 ?_ hΦ ?_ ?_⟩
  · intro L _ _ ρ
    constructor
    · intro _
      have h := hδ L (ρ.comp j)
      rw [map_comp_1] at h
      refine h.mp ⟨l, ?_⟩
      exact (is_unit_of_finite_place_eq_one w (j (δ l)) h_loc_19740).map ρ |>.ne_zero
    · intro _
      exact ⟨(), by simp⟩
  · rw [h_le_1179, hAC]
  · rw [h_le_1179]
    exact h_loc_19158

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.uniform_extension_property

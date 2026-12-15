import P.SlopeComparisonHypotheses_M58392

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

namespace field_of_valuation

open NumberField Module
open scoped LaurentSeries

variable {F : Type} [Field F]

theorem mat_110 [NumberField F] (w : FinitePlace F) (x : F) (h : w x < 1) : w x ≤ 1 / 2 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hp := FinitePlace.pos_iff (w := w) |>.mpr hx
  have h1 : 1 < w x⁻¹ := by rw [map_inv₀]; exact one_lt_inv_iff₀.mpr ⟨hp, h⟩
  rw [← FinitePlace.norm_embedding_eq] at h1
  have := FinitePlace.two_le_norm_of_one_lt_norm F _ h1
  rw [FinitePlace.norm_embedding_eq, map_inv₀] at this
  rw [le_inv_comm₀ (by norm_num) hp] at this
  simpa using this

def restrict_algebra_hom {O : Subring F} {R : Type} [CommRing R] [Algebra O R] (φ : R →ₐ[O] F) (h : ∀ r, φ r ∈ O) :
    R →ₐ[O] O where
  toRingHom := φ.toRingHom.codRestrict O h
  commutes' c := Subtype.ext (φ.commutes c)

@[simp] theorem restricted_algebra_map_apply {O : Subring F} {R : Type} [CommRing R] [Algebra O R] (φ : R →ₐ[O] F)
    (h : ∀ r, φ r ∈ O) (r : R) : (restrict_algebra_hom φ h r : F) = φ r := rfl

def exists_ball_differentiable_scaled_chart [NumberField F] (w : FinitePlace F) {O : Subring F} (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (t : ℝ)
    (ht : 0 ≤ t) : Ideal O where
  carrier := {x | w (x : F) ≤ t}
  zero_mem' := by simpa using ht
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Subring.coe_add] at *
    exact (FinitePlace.add_le w _ _).trans (max_le ha hb)
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Subring.coe_mul, map_mul] at *
    have := (hO c).1 c.2
    calc w (c : F) * w (x : F) ≤ 1 * t := by gcongr
      _ = t := one_mul t

theorem mem_place_ideal_iff [NumberField F] (w : FinitePlace F) {O : Subring F} (hO : ∀ a, a ∈ O ↔ w a ≤ 1)
    (t : ℝ) (ht : 0 ≤ t) (x : O) : x ∈ exists_ball_differentiable_scaled_chart w hO t ht ↔ w (x : F) ≤ t := Iff.rfl

theorem congruence_of_square_ideal_bound {O R : Type} [CommRing O] [CommRing R] [Algebra O R]
    [Algebra.FormallyUnramified O R]
    (φ ψ : R →ₐ[O] O) (J mutual_dependence_and_separation_1 : Ideal O) (blo_104 : J ^ 2 ≤ mutual_dependence_and_separation_1) (h : ∀ r, φ r - ψ r ∈ J) :
    ∀ r, φ r - ψ r ∈ mutual_dependence_and_separation_1 := by
  let K : Ideal (O ⧸ mutual_dependence_and_separation_1) := J.map (Ideal.Quotient.mk mutual_dependence_and_separation_1)
  have hK : K ^ 2 = ⊥ := by
    rw [← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]; exact blo_104
  have := Algebra.FormallyUnramified.comp_injective (R := O) (A := R) K hK
    (a₁ := (Ideal.Quotient.mkₐ O mutual_dependence_and_separation_1).comp φ) (a₂ := (Ideal.Quotient.mkₐ O mutual_dependence_and_separation_1).comp ψ) (by
      ext r
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
      rw [Ideal.Quotient.eq, ← map_sub]
      exact Ideal.mem_map_of_mem _ (h r))
  intro r
  have := congrArg (fun f => f r) this
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at this
  exact Ideal.Quotient.eq.mp this

theorem mem_valuation_subring_of_integral [NumberField F] (w : FinitePlace F) {O : Subring F}
    (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (x : F) (hx : IsIntegral O x) : w x ≤ 1 := by
  let V : ValuationSubring F :=
    { O with
      mem_or_inv_mem' := fun y => by
        rcases le_total (w y) 1 with h | h
        · exact Or.inl ((hO y).2 h)
        · right; show y⁻¹ ∈ O; rw [hO, map_inv₀]; exact inv_le_one_of_one_le₀ h }
  have : IsIntegral V x := hx
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 this
  exact (hO _).1 y.2


theorem exists_simultaneous_separator_3 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Algebra R F] {n : ℕ}
    (φ : Fin n → S →ₐ[R] F) (i : Fin n)
    (c : ∀ j, j ≠ i → ∃ s : S, φ i s = 1 ∧ φ j s = 0) : ∃ s, φ i s = 1 ∧ ∀ j ≠ i, φ j s = 0 := by
  classical
  choose s hs using c
  refine ⟨∏ j, if h : j = i then 1 else s j h, ?_, ?_⟩
  · rw [map_prod]
    apply Finset.prod_eq_one
    intro j _
    split_ifs with h
    · simp
    · exact (hs j h).1
  · intro k hk
    rw [map_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    simp only [hk, ↓reduceDIte]
    exact (hs k hk).2

theorem finite_formally_unramified_of_split {O R : Type} [CommRing O] [CommRing R] [Algebra O R] {n : ℕ}
    (e : R ≃ₐ[O] (Fin n → O)) : Module.Finite O R ∧ Algebra.FormallyUnramified O R :=
  ⟨Module.Finite.of_surjective e.symm.toAlgHom.toLinearMap e.symm.surjective,
    Algebra.FormallyUnramified.of_equiv e.symm⟩

theorem local_character_separation [NumberField F] {n : ℕ} {A : Subalgebra F F⸨X⸩} (χ : Fin n → A →ₐ[F] F)
    (I : Ideal A) (w : FinitePlace F) (hinj : Function.Injective χ)
    (hI : ∀ a, a ∈ I ↔ ∀ i, χ i a = 0)
    (O : Subring F) (B : Subalgebra O A) (hO : ∀ a, a ∈ O ↔ w a ≤ 1)
    (hlo_136 : Submodule.span F (B : Set A) = ⊤) :
    (Module.Finite O (B ⧸ I.comap B.val) ∧ Algebra.FormallyUnramified O (B ⧸ I.comap B.val)) →
      (∀ i, (∀ f ∈ B, w (χ i f) ≤ 1) ∧ ∀ j ≠ i, ∃ f ∈ B, w (χ i f - χ j f) = 1) := by
  classical
  let h_loc_10787 : Fin n → (B →ₐ[O] F) := fun i => ((χ i).restrictScalars O).comp B.val
  have h_loc_989 : ∀ i x, h_loc_10787 i x = χ i x.1 := fun _ _ => rfl
  have exists_det_difference_representation : ∀ x : B, x ∈ I.comap B.val ↔ ∀ i, h_loc_10787 i x = 0 := fun x => hI x.1
  have eva_108 : ∀ i j, i ≠ j → ∃ f : B, χ i f.1 ≠ χ j f.1 := by
    intro i j hij
    by_contra hc
    push Not at hc
    apply hij
    apply hinj
    have := LinearMap.ext_on hlo_136 (f := (χ i).toLinearMap) (g := (χ j).toLinearMap)
      (fun y hy => hc ⟨y, hy⟩)
    exact AlgHom.ext fun x => LinearMap.congr_fun this x
  rintro ⟨hfin, hunr⟩
  let ψ : Fin n → ((B ⧸ I.comap B.val) →ₐ[O] F) := fun i =>
    Ideal.Quotient.liftₐ _ (h_loc_10787 i) (fun x hx => (exists_det_difference_representation x).1 hx i)
  have hψ : ∀ i x, ψ i (Ideal.Quotient.mk _ x) = χ i x.1 := fun _ _ => rfl
  have noe_100 : ∀ i (x : B), w (χ i x.1) ≤ 1 := by
    intro i x
    apply mem_valuation_subring_of_integral w hO
    rw [← hψ]
    exact (Algebra.IsIntegral.isIntegral (R := O) (Ideal.Quotient.mk _ x)).map (ψ i)
  refine fun i => ⟨fun f hf => noe_100 i ⟨f, hf⟩, fun j hji => ?_⟩
  by_contra hc
  push Not at hc
  obtain ⟨f, hf⟩ := eva_108 i j hji.symm
  have hmem : ∀ k r, ψ k r ∈ O := by
    intro k r
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [hψ]
    exact (hO _).2 (noe_100 k x)
  let θ : Fin n → ((B ⧸ I.comap B.val) →ₐ[O] O) := fun k => restrict_algebra_hom (ψ k) (hmem k)
  have hθ : ∀ k x, (θ k (Ideal.Quotient.mk _ x) : F) = χ k x.1 := fun _ _ => rfl
  have key : ∀ m : ℕ, ∀ r, θ i r - θ j r ∈ exists_ball_differentiable_scaled_chart w hO ((1 / 2) ^ (m + 1)) (by positivity) := by
    intro m
    induction m with
    | zero =>
      intro r
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
      rw [mem_place_ideal_iff]
      push_cast
      rw [hθ, hθ, pow_one]
      apply mat_110
      refine lt_of_le_of_ne ?_ (hc x.1 x.2)
      rw [sub_eq_add_neg]
      refine (FinitePlace.add_le w _ _).trans (max_le (noe_100 i x) ?_)
      rw [map_neg_eq_map]
      exact noe_100 j x
    | succ m ih =>
      have := hunr
      refine congruence_of_square_ideal_bound (θ i) (θ j) _ _ ?_ ih
      rw [pow_two, Ideal.mul_le]
      intro a ha b hb
      rw [mem_place_ideal_iff] at *
      push_cast
      rw [map_mul]
      calc w (a : F) * w (b : F) ≤ (1 / 2) ^ (m + 1) * (1 / 2) ^ (m + 1) := by
            gcongr
        _ = (1 / 2) ^ (m + 1 + (m + 1)) := by rw [← pow_add]
        _ ≤ (1 / 2) ^ (m + 1 + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  apply hf
  by_contra hne'
  have hpos : 0 < w (χ i f.1 - χ j f.1) := FinitePlace.pos_iff.2 (sub_ne_zero.2 hne')
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 / 2 : ℝ) < 1)
  have := key m (Ideal.Quotient.mk _ f)
  rw [mem_place_ideal_iff] at this
  push_cast at this
  rw [hθ, hθ] at this
  have h2 : (1 / 2 : ℝ) ^ (m + 1) ≤ (1 / 2) ^ m :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  linarith


theorem finite_place_character_reduction [NumberField F] {n : ℕ} {A : Subalgebra F F⸨X⸩} (χ : Fin n → A →ₐ[F] F)
    (I : Ideal A) (w : FinitePlace F) (hinj : Function.Injective χ)
    (hI : ∀ a, a ∈ I ↔ ∀ i, χ i a = 0)
    (O : Subring F) (B : Subalgebra O A) (hO : ∀ a, a ∈ O ↔ w a ≤ 1)
    (hlo_136 : Submodule.span F (B : Set A) = ⊤) :
    (∀ i, (∀ f ∈ B, w (χ i f) ≤ 1) ∧ ∀ j ≠ i, ∃ f ∈ B, w (χ i f - χ j f) = 1) →
      (Module.Finite O (B ⧸ I.comap B.val) ∧ Algebra.FormallyUnramified O (B ⧸ I.comap B.val)) := by
  classical
  let h_loc_10787 : Fin n → (B →ₐ[O] F) := fun i => ((χ i).restrictScalars O).comp B.val
  have h_loc_989 : ∀ i x, h_loc_10787 i x = χ i x.1 := fun _ _ => rfl
  have exists_det_difference_representation : ∀ x : B, x ∈ I.comap B.val ↔ ∀ i, h_loc_10787 i x = 0 := fun x => hI x.1
  have eva_108 : ∀ i j, i ≠ j → ∃ f : B, χ i f.1 ≠ χ j f.1 := by
    intro i j hij
    by_contra hc
    push Not at hc
    apply hij
    apply hinj
    have := LinearMap.ext_on hlo_136 (f := (χ i).toLinearMap) (g := (χ j).toLinearMap)
      (fun y hy => hc ⟨y, hy⟩)
    exact AlgHom.ext fun x => LinearMap.congr_fun this x
  intro hm
  have noe_100 : ∀ i (x : B), w (χ i x.1) ≤ 1 := fun i x => (hm i).1 x.1 x.2
  let θ : Fin n → (B →ₐ[O] O) := fun k => restrict_algebra_hom (h_loc_10787 k) (fun x => (hO _).2 (noe_100 k x))
  have hcomp : ∀ k (c d : O) (x : B),
      h_loc_10787 k (c • (x - algebraMap O B d)) = (c : F) * (χ k x.1 - d) := by
    intro k c d x
    rw [map_smul, map_sub, AlgHom.commutes, h_loc_989, Algebra.smul_def]
    rfl
  have hs : ∀ i, ∃ s : B, h_loc_10787 i s = 1 ∧ ∀ j ≠ i, h_loc_10787 j s = 0 := by
    intro i
    apply exists_simultaneous_separator_3 h_loc_10787 i
    intro j hji
    obtain ⟨f, hf, h1⟩ := (hm i).2 j hji
    have hu0 : χ i f - χ j f ≠ 0 := by
      intro h
      rw [h, map_zero] at h1
      exact zero_ne_one h1
    have h_loc_11579 : (χ i f - χ j f)⁻¹ ∈ O := (hO _).2 (by rw [map_inv₀, h1]; simp)
    have h_mem_1935 : χ j f ∈ O := (hO _).2 (noe_100 j ⟨f, hf⟩)
    refine ⟨(⟨_, h_loc_11579⟩ : O) • (⟨f, hf⟩ - algebraMap O B ⟨χ j f, h_mem_1935⟩), ?_, ?_⟩
    · rw [hcomp]
      exact inv_mul_cancel₀ hu0
    · rw [hcomp]
      show _ * (χ j f - χ j f) = 0
      simp
  choose s hs1 det_eq_weight_two_minor using hs
  let Φ : B →ₐ[O] (Fin n → O) := AlgHom.pi θ
  have hΦ : ∀ x k, (Φ x k : F) = h_loc_10787 k x := fun _ _ => rfl
  have hsurj : Function.Surjective Φ := by
    intro y
    refine ⟨∑ l, y l • s l, ?_⟩
    funext k
    apply Subtype.ext
    rw [hΦ, map_sum]
    simp only [map_smul]
    rw [Finset.sum_eq_single k]
    · rw [hs1, Algebra.smul_def, mul_one]
      rfl
    · intro l _ hl
      rw [det_eq_weight_two_minor l k hl.symm, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ k) h
  have h_loc_20508 : RingHom.ker Φ = I.comap B.val := by
    ext x
    rw [RingHom.mem_ker, Ideal.mem_comap, hI]
    constructor
    · intro h k
      have := congrArg (fun z => ((z k : O) : F)) h
      simp only [hΦ, h_loc_989, Pi.zero_apply, ZeroMemClass.coe_zero] at this
      exact this
    · intro h
      funext k
      apply Subtype.ext
      exact h k
  have e : (B ⧸ I.comap B.val) ≃ₐ[O] (Fin n → O) :=
    (Ideal.quotientEquivAlgOfEq O h_loc_20508.symm).trans (Ideal.quotientKerAlgEquivOfSurjective hsurj)
  exact finite_formally_unramified_of_split e


end field_of_valuation

theorem field_of_valuation : field_extension_hypothesis_2 := by
  intro _ F _ _ g n A χ I w hinj hI
  constructor
  · rintro ⟨ι, μ, O, B, h1, h2, h3, h4, h5, abv_100, h7⟩
    exact ⟨ι, μ, O, B, h1, h2, h3, h4, h5, field_of_valuation.local_character_separation χ I w hinj hI O B h2 h4 ⟨abv_100, h7⟩⟩
  · rintro ⟨ι, μ, O, B, h1, h2, h3, h4, h5, abv_100⟩
    obtain ⟨h7, h_loc_9582⟩ := field_of_valuation.finite_place_character_reduction χ I w hinj hI O B h2 h4 abv_100
    exact ⟨ι, μ, O, B, h1, h2, h3, h4, h5, h7, h_loc_9582⟩

end w_arith.SmoothCurve_1

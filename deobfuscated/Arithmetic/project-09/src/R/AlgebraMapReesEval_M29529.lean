import Mathlib
import R.ReesConstantLocalization_M20593
import R.ReesDegreeOneMem_M25636

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

universe u v

section Ring

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

def polynomial_to_localization (φ : R →+* S) (s : S) : Polynomial R →+* Localization.Away s :=
  Polynomial.eval₂RingHom
    (((algebraMap S (Localization.Away s)) : S →+* Localization.Away s).comp φ)
    (Localization.Away.invSelf s)

theorem eval_away_monomial (φ : R →+* S) (s : S) (n : ℕ) (r : R) :
    polynomial_to_localization φ s (Polynomial.monomial n r) =
      algebraMap S (Localization.Away s) (φ r) * Localization.Away.invSelf s ^ n := by
  simp [polynomial_to_localization]

theorem exists_coeff_of_mem_pow (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (n : ℕ) (r : R) (hr : r ∈ I ^ n) :
    ∃ c : S, φ r = c * s ^ n := by
  have hmem : φ r ∈ Ideal.span {s ^ n} := by
    have h1 : φ r ∈ Ideal.map φ (I ^ n) := Ideal.mem_map_of_mem φ hr
    rwa [Ideal.map_pow, hI, Ideal.span_singleton_pow] at h1
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
  exact ⟨c, by rw [hc, mul_comm]⟩

private theorem away_mul_inv_self {T : Type v} [CommRing T] (t : T) :
    algebraMap T (Localization.Away t) t * Localization.Away.invSelf t = 1 := by
  have h : Localization.Away.invSelf t
      = Localization.mk 1 ⟨t, Submonoid.mem_powers t⟩ := rfl
  rw [h, Localization.mk_eq_mk', mul_comm, IsLocalization.mk'_spec, map_one]

theorem exists_rees_eval_lift (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (p : ↥(reesAlgebra I)) :
    ∃ c : S, algebraMap S (Localization.Away s) c = polynomial_to_localization φ s (p : Polynomial R) := by
  have hmem : ∀ i : ℕ, (p : Polynomial R).coeff i ∈ I ^ i := by
    have hp := p.2
    rw [mem_reesAlgebra_iff] at hp
    exact hp
  have key : ∀ i : ℕ, ∃ c : S, φ ((p : Polynomial R).coeff i) = c * s ^ i := fun i =>
    exists_coeff_of_mem_pow I φ s hI i ((p : Polynomial R).coeff i) (hmem i)
  choose c hc using key
  refine ⟨∑ i ∈ Finset.range ((p : Polynomial R).natDegree + 1), c i, ?_⟩
  have h_loc_15349 : polynomial_to_localization φ s (p : Polynomial R) =
      Polynomial.eval₂
        (((algebraMap S (Localization.Away s)) : S →+* Localization.Away s).comp φ)
        (Localization.Away.invSelf s) (p : Polynomial R) := rfl
  rw [map_sum, h_loc_15349, Polynomial.eval₂_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RingHom.comp_apply, hc i, map_mul, map_pow, mul_assoc, ← mul_pow,
    away_mul_inv_self s, one_pow, mul_one]

def rees_eval (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (_hs : s ∈ nonZeroDivisors S)
    (p : ↥(reesAlgebra I)) : S :=
  (exists_rees_eval_lift I φ s hI p).choose

theorem algebra_map_rees_eval (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (hs : s ∈ nonZeroDivisors S)
    (p : ↥(reesAlgebra I)) :
    algebraMap S (Localization.Away s) (rees_eval I φ s hI hs p) =
      polynomial_to_localization φ s (p : Polynomial R) :=
  (exists_rees_eval_lift I φ s hI p).choose_spec

private theorem rees_eval_one (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (hs : s ∈ nonZeroDivisors S) :
    rees_eval I φ s hI hs 1 = 1 := by
  have hinj : Function.Injective (algebraMap S (Localization.Away s)) :=
    IsLocalization.injective (Localization.Away s) (Submonoid.powers_le.mpr hs)
  apply hinj
  rw [algebra_map_rees_eval I φ s hI hs 1]
  simp

private theorem rees_eval_mul (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (hs : s ∈ nonZeroDivisors S)
    (p q : ↥(reesAlgebra I)) :
    rees_eval I φ s hI hs (p * q) = rees_eval I φ s hI hs p * rees_eval I φ s hI hs q := by
  have hM : Submonoid.powers s ≤ nonZeroDivisors S := by
    intro x hx
    obtain ⟨n, rfl⟩ := hx
    exact pow_mem hs n
  have hinj : Function.Injective (algebraMap S (Localization.Away s)) :=
    IsLocalization.injective (S := Localization.Away s) (M := Submonoid.powers s) hM
  apply hinj
  have hcoe : ((p * q : ↥(reesAlgebra I)) : Polynomial R)
      = (p : Polynomial R) * (q : Polynomial R) := rfl
  rw [map_mul, algebra_map_rees_eval, algebra_map_rees_eval, algebra_map_rees_eval, hcoe, map_mul]

private theorem rees_eval_zero (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (hs : s ∈ nonZeroDivisors S) :
    rees_eval I φ s hI hs 0 = 0 := by
  have hinj : Function.Injective (algebraMap S (Localization.Away s)) :=
    IsLocalization.injective (Localization.Away s) (Submonoid.powers_le.mpr hs)
  apply hinj
  rw [algebra_map_rees_eval I φ s hI hs 0]
  simp

private theorem rees_eval_add (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (hs : s ∈ nonZeroDivisors S)
    (p q : ↥(reesAlgebra I)) :
    rees_eval I φ s hI hs (p + q) = rees_eval I φ s hI hs p + rees_eval I φ s hI hs q := by
  have hM : Submonoid.powers s ≤ nonZeroDivisors S := by
    intro x hx
    obtain ⟨n, rfl⟩ := hx
    exact pow_mem hs n
  have hinj : Function.Injective (algebraMap S (Localization.Away s)) :=
    IsLocalization.injective (S := Localization.Away s) (M := Submonoid.powers s) hM
  apply hinj
  have hcoe : ((p + q : ↥(reesAlgebra I)) : Polynomial R)
      = (p : Polynomial R) + (q : Polynomial R) := rfl
  rw [map_add, algebra_map_rees_eval, algebra_map_rees_eval, algebra_map_rees_eval, hcoe, map_add]

def rees_specialization (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (hs : s ∈ nonZeroDivisors S) :
    ↥(reesAlgebra I) →+* S where
  toFun := rees_eval I φ s hI hs
  map_one' := rees_eval_one I φ s hI hs
  map_mul' := rees_eval_mul I φ s hI hs
  map_zero' := rees_eval_zero I φ s hI hs
  map_add' := rees_eval_add I φ s hI hs

theorem ideal_algebra_maps_agree (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (hs : s ∈ nonZeroDivisors S)
    (p : ↥(reesAlgebra I)) :
    rees_specialization I φ s hI hs p = rees_eval I φ s hI hs p := rfl

theorem rees_eval_algebra_map (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (hs : s ∈ nonZeroDivisors S) (r : R) :
    rees_specialization I φ s hI hs (algebraMap R ↥(reesAlgebra I) r) = φ r := by
  have hinj : Function.Injective (algebraMap S (Localization.Away s)) :=
    IsLocalization.injective (Localization.Away s) (Submonoid.powers_le.mpr hs)
  apply hinj
  rw [ideal_algebra_maps_agree, algebra_map_rees_eval I φ s hI hs]
  have hcoe : ((algebraMap R ↥(reesAlgebra I) r : ↥(reesAlgebra I)) : Polynomial R)
      = Polynomial.C r := rfl
  rw [hcoe]
  simp [polynomial_to_localization]

theorem ideal_fraction_self (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (hs : s ∈ nonZeroDivisors S)
    (b : R) (hb : b ∈ I) (hbs : φ b = s) :
    rees_specialization I φ s hI hs (rees_element I b hb) = 1 := by
  have hinj : Function.Injective (algebraMap S (Localization.Away s)) :=
    IsLocalization.injective (Localization.Away s) (Submonoid.powers_le.mpr hs)
  apply hinj
  rw [ideal_algebra_maps_agree, algebra_map_rees_eval I φ s hI hs, map_one, coe_rees_generator,
    eval_away_monomial, hbs, pow_one]
  exact away_mul_inv_self s

theorem rees_eval_generator (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (hs : s ∈ nonZeroDivisors S)
    (a : ↥I) (ha : φ (a : R) = s) :
    rees_specialization I φ s hI hs (rees_degree_one I a) = 1 := by
  have hinj : Function.Injective (algebraMap S (Localization.Away s)) :=
    IsLocalization.injective (Localization.Away s) (Submonoid.powers_le.mpr hs)
  apply hinj
  rw [ideal_algebra_maps_agree, algebra_map_rees_eval I φ s hI hs, coe_rees_degree_one, eval_away_monomial, ha,
    pow_one, away_mul_inv_self,
    map_one (algebraMap S (Localization.Away s))]

end Ring

section Scheme

variable {R : Type u} [CommRing R]

def spec_global_sections_map {W : Scheme.{u}} (g : W ⟶ Spec (CommRingCat.of R)) : R →+* Γ(W, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ g.appTop).hom

theorem spec_ring_map_eq {W : Scheme.{u}} (g : W ⟶ Spec (CommRingCat.of R)) :
    spec_global_sections_map g = ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ g.appTop).hom := rfl

private def homogeneous_away_to_away {B : Type u} [CommRing B] (J : Ideal B) (a : ↥J) :
    HomogeneousLocalization.Away (rees_graded_piece J) (rees_degree_one J a) →+*
      Localization.Away (rees_degree_one J a) where
  toFun := HomogeneousLocalization.val
  map_one' := by simp
  map_mul' := fun p q => by simp
  map_zero' := by simp
  map_add' := fun p q => by simp

private theorem rees_chart_val_eq {B : Type u} [CommRing B] (J : Ideal B) (a : ↥J)
    (p : HomogeneousLocalization.Away (rees_graded_piece J) (rees_degree_one J a)) :
    homogeneous_away_to_away J a p = HomogeneousLocalization.val p := rfl

private theorem rees_powers_regular {B : Type u} [CommRing B] (J : Ideal B)
    {T : Type v} [CommRing T] (φ : B →+* T) (a : ↥J)
    (hgen : Ideal.map φ J = Ideal.span {φ (a : B)})
    (hnzd : φ (a : B) ∈ nonZeroDivisors T) :
    ∀ y : Submonoid.powers (rees_degree_one J a),
      IsUnit (rees_specialization J φ (φ (a : B)) hgen hnzd (y : ↥(reesAlgebra J))) := by
  intro y
  obtain ⟨n, hn⟩ := y.2
  have hy : (y : ↥(reesAlgebra J)) = rees_degree_one J a ^ n := hn.symm
  rw [hy, map_pow, rees_eval_generator J φ (φ (a : B)) hgen hnzd a rfl, one_pow]
  exact isUnit_one

private def blowup_chart_coordinate_1 {B : Type u} [CommRing B] (J : Ideal B)
    {T : Type v} [CommRing T] (φ : B →+* T) (a : ↥J)
    (hgen : Ideal.map φ J = Ideal.span {φ (a : B)})
    (hnzd : φ (a : B) ∈ nonZeroDivisors T) :
    HomogeneousLocalization.Away (rees_graded_piece J) (rees_degree_one J a) →+* T :=
  RingHom.comp
    (IsLocalization.lift (S := Localization.Away (rees_degree_one J a))
      (g := rees_specialization J φ (φ (a : B)) hgen hnzd) (rees_powers_regular J φ a hgen hnzd))
    (homogeneous_away_to_away J a)

private theorem blowup_chart_coordinate_apply {B : Type u} [CommRing B] (J : Ideal B)
    {T : Type v} [CommRing T] (φ : B →+* T) (a : ↥J)
    (hgen : Ideal.map φ J = Ideal.span {φ (a : B)})
    (hnzd : φ (a : B) ∈ nonZeroDivisors T) (r : B) :
    blowup_chart_coordinate_1 J φ a hgen hnzd (blowup_chart_map J a r) = φ r := by
  have hcoe : ((algebraMap B ↥(reesAlgebra J) r : ↥(reesAlgebra J)) : Polynomial B)
      = Polynomial.C r := rfl
  have h1 : ((rees_degree_zero_equiv J r : ↥(rees_graded_piece J 0)) : ↥(reesAlgebra J))
      = algebraMap B ↥(reesAlgebra J) r := by
    apply Subtype.ext
    rw [coe_rees_constant, hcoe]
  have hz : HomogeneousLocalization.val
        (HomogeneousLocalization.fromZeroRingHom (rees_graded_piece J)
          (Submonoid.powers (rees_degree_one J a)) (rees_degree_zero_equiv J r))
      = Localization.mk ((rees_degree_zero_equiv J r : ↥(rees_graded_piece J 0)) : ↥(reesAlgebra J)) 1 := rfl
  have com_102 : HomogeneousLocalization.val (blowup_chart_map J a r)
      = algebraMap ↥(reesAlgebra J) (Localization.Away (rees_degree_one J a))
          (algebraMap B ↥(reesAlgebra J) r) := by
    rw [rees_localization_membership, hz, h1, Localization.mk_one_eq_algebraMap]
  unfold blowup_chart_coordinate_1
  rw [RingHom.comp_apply, rees_chart_val_eq, com_102, IsLocalization.lift_eq,
    rees_eval_algebra_map]

theorem exists_chart_lift_of_non_zero_divisor (I : Ideal R) {W : Scheme.{u}} [IsAffine W]
    (g : W ⟶ Spec (CommRingCat.of R)) (a : ↥I)
    (hgen : Ideal.map (spec_global_sections_map g) I = Ideal.span {spec_global_sections_map g (a : R)})
    (hnzd : spec_global_sections_map g (a : R) ∈ nonZeroDivisors Γ(W, ⊤)) :
    ∃ h : W ⟶ ideal_scheme I,
      h ≫ SchemeBlowup.ideal_scheme_morphism I = g ∧
        Set.range h.base ⊆ Set.range (blowup_chart_morphism I a).base := by
  refine ⟨W.toSpecΓ ≫
      Spec.map (CommRingCat.ofHom (blowup_chart_coordinate_1 I (spec_global_sections_map g) a hgen hnzd)) ≫
        blowup_chart_morphism I a, ?_, ?_⟩
  · have h2 : blowup_chart_morphism I a ≫ SchemeBlowup.ideal_scheme_morphism I
        = Spec.map (CommRingCat.ofHom (blowup_chart_map I a)) := by
      rw [rees_chart_localization, blowup_chart_algebra_map]
    have h3 : CommRingCat.ofHom (blowup_chart_map I a) ≫
          CommRingCat.ofHom (blowup_chart_coordinate_1 I (spec_global_sections_map g) a hgen hnzd)
        = CommRingCat.ofHom (spec_global_sections_map g) := by
      rw [← CommRingCat.ofHom_comp]
      exact congrArg CommRingCat.ofHom
        (RingHom.ext fun r => blowup_chart_coordinate_apply I (spec_global_sections_map g) a hgen hnzd r)
    have nat : W.toSpecΓ ≫ Spec.map g.appTop = g ≫ (Spec (CommRingCat.of R)).toSpecΓ := by
      rw [Scheme.toSpecΓ_naturality]
    have exi_200 : (Spec (CommRingCat.of R)).toSpecΓ ≫
        Spec.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv = 𝟙 (Spec (CommRingCat.of R)) := by
      simp
    rw [Category.assoc, Category.assoc, h2, ← Spec.map_comp, h3, spec_ring_map_eq,
      CommRingCat.ofHom_hom, Spec.map_comp, ← Category.assoc, nat, Category.assoc, exi_200,
      Category.comp_id]
  · rintro x ⟨w, rfl⟩
    exact ⟨(W.toSpecΓ ≫
      Spec.map (CommRingCat.ofHom (blowup_chart_coordinate_1 I (spec_global_sections_map g) a hgen hnzd))).base w,
      by simp⟩

end Scheme

end SchemeGeometry_7

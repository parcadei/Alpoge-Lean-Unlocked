import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.TotallySplit
import P.ExistsChartForParameterFiber_M67869

section

namespace ExplicitBounds_1.SchemeModel

open MvPolynomial
variable {α β J κ : Type} [Finite J] [Finite κ] {ι : J → Type} [∀ j, Finite (ι j)]
section
variable {A B Ω σ M : Type}

noncomputable def map_coeffs_on_support [CommRing A] [CommRing B] (l : A → B) (p : MvPolynomial σ A) :
    MvPolynomial σ B := ∑ m ∈ p.support, monomial m (l (p.coeff m))

theorem weighted_homogeneous_coefficient_transform [CommRing A] [CommRing B] [AddCommMonoid M] (l : A →
    B) {p : MvPolynomial σ A}
    {w : σ → M} {d : M} (h : IsWeightedHomogeneous w p d) :
      IsWeightedHomogeneous w (map_coeffs_on_support l p) d :=
  IsWeightedHomogeneous.sum _ _ _ fun _ hm =>
    isWeightedHomogeneous_monomial _ _ _ (h (mem_support_iff.1 hm))

theorem eval_coefficient_transform [CommRing A] [CommRing B] [CommRing Ω] (l : A → B) (e : B →+* Ω) (x : σ → Ω)
    (p : MvPolynomial σ A) : eval₂ e x (map_coeffs_on_support l p) =
      ∑ m ∈ p.support, e (l (p.coeff m)) * ∏ s ∈ m.support, x s ^ m s := by
  simp only [map_coeffs_on_support, eval₂_sum, eval₂_monomial, Finsupp.prod]

theorem multihomogeneous_eval_smul [CommRing A] [Field Ω] (e : A →+* Ω) {J : Type} {ι : J →
    Type}
    {p : MvPolynomial (Σ j, ι j) A} {d : J →₀ ℕ}
    (h : IsWeightedHomogeneous (fun s : Σ j, ι j => Finsupp.single s.1 1) p d)
    {x x' : ∀ j, ι j → Ω} {c : J → Ω} (hc : ∀ j, x' j = c j • x j) :
    eval₂ e (fun s => x' s.1 s.2) p =
      (d.prod fun j n => c j ^ n) * eval₂ e (fun s => x s.1 s.2) p := by
  have key : ∀ m : (Σ j, ι j) →₀ ℕ, ((Finsupp.weight (fun s : Σ j, ι j => Finsupp.single s.1 1)
      m).prod fun j n => c j ^ n) = m.prod fun s n => c s.1 ^ n := fun m => by
    induction m using Finsupp.induction_linear with
    | zero => simp
    | add m m' a b =>
      rw [map_add, Finsupp.prod_add_index' (by simp) fun _ _ _ => pow_add _ _ _,
        Finsupp.prod_add_index' (by simp) fun _ _ _ => pow_add _ _ _, a, b]
    | single s n => simp [Finsupp.weight_single]
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [← h (mem_support_iff.1 hm), key, mul_left_comm, Finsupp.prod, ← Finset.prod_mul_distrib]
  simp only [hc, Pi.smul_apply, smul_eq_mul, mul_pow]

theorem prod_pow_ne_zero [Field Ω] {J : Type} (d : J →₀ ℕ) {c : J → Ω} (h : ∀ j, c j ≠ 0) :
    (d.prod fun j n => c j ^ n) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (h j)

end

end ExplicitBounds_1.SchemeModel

section
open ExplicitBounds_1.torsion_conjecture
namespace ExplicitBounds_1.SchemeModel

open CategoryTheory AlgebraicGeometry Limits MvPolynomial
section

theorem exists_grading_of_homogeneous_kernel_1 {K A ι : Type} [Field K] [CommRing A]
    [Algebra K A]
    {π : MvPolynomial ι K →ₐ[K] A} (hπ : Function.Surjective π)
    (hk : ∀ p n, π p = 0 → π (homogeneousComponent n p) = 0) :
    Nonempty (GradedAlgebra fun n => (homogeneousSubmodule ι K n).map π.toLinearMap) := by
  classical
  have h : DirectSum.IsInternal fun n => (homogeneousSubmodule ι K n).map π.toLinearMap := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => DFinsupp.ext fun m => Subtype.ext ?_,
      fun a => ?_⟩
    · choose p hp e using fun n => (z n).2
      by_contra c
      have h1 := hk (∑ n ∈ DFinsupp.support z, p n) m (by
        rw [map_sum, ← hz, DirectSum.coeAddMonoidHom_eq_dfinsuppSum]
        exact Finset.sum_congr rfl fun n _ => e n)
      simp only [map_sum, fun n => homogeneousComponent_of_mem (m := m) (hp n), apply_ite π,
        map_zero, Finset.sum_ite_eq] at h1
      rw [ite_eq_left (DFinsupp.mem_support_iff.2 fun k => c (congrArg _ k))] at h1
      exact c ((e m).symm.trans h1)
    · obtain ⟨p, rfl⟩ := hπ a
      refine ⟨∑ n ∈ Finset.range (p.totalDegree + 1), DirectSum.of _ n
        ⟨_, _, homogeneousComponent_mem n p, rfl⟩, ?_⟩
      rw [map_sum, ← congrArg π (sum_homogeneousComponent p), map_sum]
      exact Finset.sum_congr rfl fun n _ => DirectSum.coeAddMonoidHom_of _ _ _
  exact ⟨{ h.chooseDecomposition with
    one_mem := ⟨1, isHomogeneous_one ι K, map_one π⟩
    mul_mem := fun _ _ _ _ ⟨p, hp, e⟩ ⟨q, hq, e'⟩ =>
      ⟨p * q, IsHomogeneous.mul hp hq, e ▸ e' ▸ map_mul π p q⟩ }⟩

end

end ExplicitBounds_1.SchemeModel

end

section
open ExplicitBounds_1.torsion_conjecture
namespace ExplicitBounds_1.SchemeModel

open CategoryTheory AlgebraicGeometry Limits MvPolynomial
variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E'] {e : rational_alg_closure →+* ℂ}
    {ι κ : Type}
  [Fintype ι] [Fintype κ] {Λ : AddSubgroup E} {Λ' : AddSubgroup E'} {f : E → ι → ℂ} {f' : E' → κ →
    ℂ}
  {K F : padic_galois_group}
section
open Filter Topology

theorem eval_weighted_homogeneous_scale_2 {A Ω σ M : Type} [CommRing A] [CommRing Ω]
    [AddCommMonoid M] (e : A →+* Ω)
    {w : σ → M} (φ : Multiplicative M →* Ω) (x : σ → Ω) {p : MvPolynomial σ A} {d : M}
    (h : IsWeightedHomogeneous w p d) :
    eval₂ e (fun s => φ (.ofAdd (w s)) * x s) p = φ (.ofAdd d) * eval₂ e x p := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [← h (mem_support_iff.1 hm), Finsupp.weight_apply, Finsupp.sum, ofAdd_sum, map_prod]
  simp only [mul_pow, Finset.prod_mul_distrib, ofAdd_nsmul, map_pow]
  ring

noncomputable def monomial_eval_hom {J Ω : Type} [CommRing Ω] (c : J → Ω) :
    Multiplicative (J →₀ ℕ) →* Ω where
  toFun d := d.toAdd.prod fun j n => c j ^ n
  map_one' := rfl
  map_mul' _ _ := Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _

theorem exists_common_multihomogeneous_scale {A Ω J : Type} {ι : J → Type} [CommRing A] [Field Ω]
    (e : A →+* Ω) {c : J → Ω}
    (hc : ∀ j, c j ≠ 0) (d : J →₀ ℕ) : ∃ t : Ω, t ≠ 0 ∧ ∀ (x : (Σ j, ι j) → Ω)
      (p : MvPolynomial (Σ j, ι j) A),
      IsWeightedHomogeneous (fun s : Σ j, ι j => Finsupp.single s.1 1) p d →
      eval₂ e (fun s => c s.1 * x s) p = t * eval₂ e x p :=
  ⟨monomial_eval_hom c (.ofAdd d), Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hc j),
    fun x p h => by
    rw [← eval_weighted_homogeneous_scale_2 e (monomial_eval_hom c) x h]
    congr 1
    funext s
    exact congrArg (· * x s) ((Finsupp.prod_single_index (h := fun j n => c j ^ n)
      (pow_zero _)).trans (pow_one _)).symm⟩

theorem eval2_smul_of_is_homogeneous_3 {A Ω σ : Type} [CommRing A] [CommRing Ω] (e : A →+* Ω)
    (c : Ω) (x : σ → Ω)
    {p : MvPolynomial σ A} {d : ℕ} (h : p.IsHomogeneous d) :
    eval₂ e (c • x) p = c ^ d * eval₂ e x p := by
  have := eval_weighted_homogeneous_scale_2 e (powersHom Ω c) x h
  simp only [powersHom_apply, toAdd_ofAdd, Pi.one_apply, pow_one] at this
  exact this

theorem eval_map_eq_map_eval_2 {A Ω σ : Type} [CommRing A] [CommRing Ω] (e : A →+* Ω)
    (x : σ → A)
    (p : MvPolynomial σ A) : eval₂ e (fun s => e (x s)) p = e (eval x p) :=
  (eval₂_comp_left e (RingHom.id _) x p).symm

theorem exists_coefficient_projections {A Ω σ : Type} [Field A] [Field Ω]
    (e : A →+* Ω) :
    ∃ (B : Type) (l : B → Ω →+ A) (π : B → MvPolynomial σ Ω → MvPolynomial σ A),
      (∀ b a x, l b (e a * x) = a * l b x) ∧ (∀ b p m, (π b p).coeff m = l b (p.coeff m)) ∧
      (∀ b p w, eval w (π b p) = l b (eval (fun s => e (w s)) p)) ∧
      ∀ p x, (∀ b, eval₂ e x (π b p) = 0) → eval x p = 0 := by
  classical
  let _ := e.toAlgebra
  let B := Module.Basis.ofVectorSpace A Ω
  have l1 : ∀ b a x, B.coord b (e a * x) = a * B.coord b x := fun b a x => by
    rw [← smul_eq_mul a, ← map_smul, Algebra.smul_def]; rfl
  refine ⟨_, fun b => (B.coord b).toAddMonoidHom,
    fun b p => ∑ m ∈ p.support, monomial m (B.coord b (p.coeff m)), l1, fun b p m => ?_,
    fun b p w => ?_, fun p x h => ?_⟩
  · simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
    split_ifs with c
    · rfl
    · rw [not_not.1 c, map_zero]
  · rw [map_sum, eval_eq, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [eval_monomial, ← map_pow, ← map_prod]
    rw [mul_comm (p.coeff m), LinearMap.toAddMonoidHom_coe, l1, mul_comm]
    rfl
  · let S := p.support.biUnion fun m => (B.repr (p.coeff m)).support
    have k : ∀ m ∈ p.support, p.coeff m = ∑ b ∈ S, e (B.coord b (p.coeff m)) * B b := fun m hm => by
      conv_lhs => rw [← B.linearCombination_repr (p.coeff m), Finsupp.linearCombination_apply,
        Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem
          (fun m => (B.repr (p.coeff m)).support) hm) (fun i a => a • B i) fun _ _ => zero_smul _ _]
      exact Finset.sum_congr rfl fun b _ => Algebra.smul_def _ _
    rw [eval_eq, Finset.sum_congr rfl fun m hm => by rw [k m hm, Finset.sum_mul], Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    have := congrArg (· * B b) (h b)
    simp only [eval₂_sum, eval₂_monomial, zero_mul, Finset.sum_mul] at this
    rw [← this]
    exact Finset.sum_congr rfl fun m _ => mul_right_comm _ _ _

theorem continuous_eval_of_continuous_coordinates {A σ X : Type} [CommRing A] [TopologicalSpace X]
    (e : A →+* ℂ) {g : X → σ → ℂ}
    (hg : ∀ s, Continuous fun x => g x s) (p : MvPolynomial σ A) :
    Continuous fun x => eval₂ e (g x) p := by
  simp only [eval₂_eq]
  fun_prop

end

end ExplicitBounds_1.SchemeModel

end

end

section

open ExplicitBounds_1.AbelianVariety_1
namespace ExplicitBounds_1.SchemeModel

open CategoryTheory AlgebraicGeometry Limits MvPolynomial HomogeneousLocalization
section
variable {R S : Type} [CommRing R] [CommRing S] {Y : Scheme.{0}} (j : Spec (.of S) ⟶ Y)
  [IsOpenImmersion j]

noncomputable def sections_on_open_image : S →+* Γ(Y, j ''ᵁ ⊤) :=
  ((Scheme.ΓSpecIso (.of S)).inv ≫ (j.appIso ⊤).inv).hom

theorem scheme_map_surjective_1 : Function.Surjective (sections_on_open_image j) :=
  (ConcreteCategory.bijective_of_isIso _).2

theorem le_preimage_and_section_value_spec_map_comp (φ : S →+* R) : ⊤ ≤ (spec_map_2 φ ≫ j) ⁻¹ᵁ (j ''ᵁ ⊤) ∧
    ∀ a, sectionValue_1 (spec_map_2 φ ≫ j) (j ''ᵁ ⊤) (sections_on_open_image j a) = φ a := by
  have h : ⊤ ≤ j ⁻¹ᵁ (j ''ᵁ ⊤) := (j.preimage_image_eq ⊤).ge
  have h' : ⊤ ≤ (spec_map_2 φ ≫ j) ⁻¹ᵁ (j ''ᵁ ⊤) := fun x _ => h (Set.mem_univ (spec_map_2 φ x))
  refine ⟨h', fun a => ?_⟩
  rw [sectionValue_1, dite_eq_left h',
    ← Scheme.Hom.appLE_comp_appLE (spec_map_2 φ) j _ ⊤ ⊤ h le_rfl]
  refine (congrArg (fun f => f.hom (j.appLE _ ⊤ h (sections_on_open_image j a)))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ))).trans ?_
  rw [← Scheme.Hom.appIso_hom']
  simp [sections_on_open_image]

theorem exists_spec_map_factorization_1 {P : Spec (.of R) ⟶ Y} (h : ⊤ ≤ P ⁻¹ᵁ (j ''ᵁ ⊤)) :
    ∃ φ : S →+* R, P = spec_map_2 φ ≫ j := by
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (IsOpenImmersion.lift j P (by
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, -, e⟩ := h (Set.mem_univ x)
    exact ⟨y, e⟩))
  exact ⟨φ.hom, (IsOpenImmersion.lift_fac j P _).symm.trans (congrArg (· ≫ j) hφ.symm)⟩

private theorem basic_open_eq_immersion_image (a : S) :
    Y.basicOpen (sections_on_open_image j a) = j ''ᵁ PrimeSpectrum.basicOpen a := by
  rw [← basicOpen_eq_of_affine (R := .of S), Scheme.image_basicOpen]
  rfl

theorem eval_two_smul_of_is_homogeneous {ι : Type} {Q : MvPolynomial ι S} {l : ℕ}
    (h : Q.IsHomogeneous l) (e : S →+* R)
    (c : R) (v : ι → R) : eval₂ e (c • v) Q = c ^ l * eval₂ e v Q := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, h.degree_eq_sum_deg_support hd]
  ring

end

private theorem geometrically_integral_open_subscheme {F : Type} [Field F]
    {V Y : Scheme.{0}}
    (v : V ⟶ Y) (s : Y ⟶ Spec (.of F))
    [IsOpenImmersion v] [Nonempty V] [GeometricallyIntegral s] : GeometricallyIntegral (v ≫ s) := by
  refine ⟨fun K _ y Z a b h => ?_⟩
  have : IsIntegral (pullback s y) :=
    pullback_of_geometrically GeometricallyIntegral.geometrically_isIntegral K y
  have : Surjective y := ⟨fun x => ⟨IsLocalRing.closedPoint K, Subsingleton.elim _ _⟩⟩
  have : Surjective a := MorphismProperty.of_isPullback h.flip ‹_›
  have : Nonempty Z := a.surjective.nonempty
  exact isIntegral_of_isOpenImmersion (h.isoPullback.hom ≫
    (pullbackRightPullbackFstIso s y v).inv ≫ pullback.snd v (pullback.fst s y))

variable {K A ι : Type} [Field K] [CommRing A] [Algebra K A] (𝒜 : ℕ →
    Submodule K A) [GradedAlgebra 𝒜]

private theorem pow_mul_away_mk_1 {f : A} (hf : f ∈ 𝒜 1) (n : ℕ) (a : A) (ha) :
    algebraMap A (Localization.Away f) f ^ n *
      algebraMap _ (Localization.Away f) (Away.mk 𝒜 hf n a ha) = algebraMap A _ a := by
  rw [HomogeneousLocalization.algebraMap_apply, Away.val_mk, Localization.mk_eq_mk', ← map_pow]
  exact IsLocalization.mk'_spec' _ a (⟨f ^ n, n, rfl⟩ : Submonoid.powers f)

noncomputable def scalar_to_away (f : A) : K →+* Away 𝒜 f :=
  (fromZeroRingHom 𝒜 _).comp (algebraMap K (𝒜 0))

private theorem away_algebra_map_comp_1 (f : A) :
    (algebraMap _ (Localization.Away f)).comp (scalar_to_away 𝒜 f) =
    (algebraMap A _).comp (algebraMap K A) :=
  RingHom.ext fun _ => Localization.mk_one_eq_algebraMap _

noncomputable def scheme_over_field_2 : Over (Spec (.of K)) :=
  Over.mk (Proj.toSpecZero 𝒜 ≫ spec_map_2 (algebraMap K (𝒜 0)))

section
variable {𝒜} {f : A} {m : ℕ} (hf : f ∈ 𝒜 m) (hm : 0 < m)

noncomputable def affine_localization_map : Spec (.of (Away 𝒜 f)) ⟶ (scheme_over_field_2 𝒜).left := Proj.awayι 𝒜 f hf hm

instance : IsOpenImmersion (affine_localization_map hf hm) :=
  inferInstanceAs (IsOpenImmersion (Proj.awayι 𝒜 f hf hm))

private theorem chart_image_top : affine_localization_map hf hm ''ᵁ ⊤ = Proj.basicOpen 𝒜 f :=
  (Scheme.Hom.image_top_eq_opensRange _).trans (Proj.opensRange_awayι 𝒜 f hf hm)

private theorem chart_comp_eq_spec_map :
    affine_localization_map hf hm ≫ (scheme_over_field_2 𝒜).hom = spec_map_2 (scalar_to_away 𝒜 f) :=
  (Proj.awayι_toSpecZero_assoc 𝒜 f hf hm _).trans (Spec.map_comp _ _).symm

private theorem away_map_spec_compatibility {R : Type} [CommRing R] {g x : A} {n : ℕ}
    (hg : g ∈ 𝒜 n)
    (hx : x = f * g)
    (h : x ∈ 𝒜 (m + n)) (h' : 0 < m + n) (φ : Away 𝒜 x →+* R) :
    spec_map_2 (φ.comp (awayMap 𝒜 hg hx)) ≫ affine_localization_map hf hm = spec_map_2 φ ≫ affine_localization_map h
      h' := by
  rw [spec_map_2, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  exact congrArg _ (Proj.SpecMap_awayMap_awayι 𝒜 hf hm hg hx)

private theorem exists_affine_point_of_ring_hom {R : Type} [CommRing R] {e : K →+* R}
    {P : spec_over_field e ⟶ scheme_over_field_2 𝒜}
    (h : ⊤ ≤ P.left ⁻¹ᵁ (affine_localization_map hf hm ''ᵁ ⊤)) :
      ∃ φ : Away 𝒜 f →+* R, φ.comp (scalar_to_away 𝒜 f) = e ∧
      ∀ a, sectionValue_1 P.left (affine_localization_map hf hm ''ᵁ ⊤) (sections_on_open_image _ a) = φ a := by
  obtain ⟨φ, hφ⟩ := exists_spec_map_factorization_1 _ h
  refine ⟨φ, congrArg CommRingCat.Hom.hom (Spec.map_injective (Eq.trans ?_ (Over.w P))),
    fun a => hφ ▸ (le_preimage_and_section_value_spec_map_comp _ φ).2 a⟩
  refine Eq.trans ?_ (congrArg (· ≫ (scheme_over_field_2 𝒜).hom) hφ.symm)
  rw [Category.assoc, chart_comp_eq_spec_map, ← Spec.map_comp]
  rfl

end

theorem geometrically_integral_of_degree_one_ne_zero [IsDomain A] [GeometricallyIntegral
    (spec_map_2 (algebraMap K A))] {f : A}
    (hf : f ∈ 𝒜 1) (pair_eq_code_of_equality : f ≠ 0) : GeometricallyIntegral (scheme_over_field_2 𝒜).hom := by
  have inj : ∀ g : A, Function.Injective (algebraMap (Away 𝒜 g) (Localization.Away g)) :=
    fun g => val_injective _
  have : AlgebraicGeometry.IsReduced (scheme_over_field_2 𝒜).left := by
    have : ∀ i, IsReduced ((Proj.affineOpenCover 𝒜).openCover.X i) := fun i =>
      have := isReduced_of_injective _ (inj i.2.1)
      inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (.of (Away 𝒜 i.2.1))))
    exact IsReduced.of_openCover _ (Proj.affineOpenCover 𝒜).openCover
  have : IsDomain (Localization.Away f) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors pair_eq_code_of_equality)
  have : IsDominant (spec_map_2 (algebraMap (Away 𝒜 f) (Localization.Away f))) :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).2
      (((RingHom.injective_iff_ker_eq_bot _).1 (inj f)).trans_le bot_le)⟩
  have : IsDominant (affine_localization_map hf one_pos) := by
    let η : ProjectiveSpectrum 𝒜 := ⟨⊥, Ideal.isPrime_bot, fun h => pair_eq_code_of_equality (h (show f ∈
      HomogeneousIdeal.irrelevant 𝒜 from DirectSum.decompose_of_mem_ne 𝒜 hf one_ne_zero))⟩
    refine ⟨fun x => closure_mono (s := {η}) (Set.singleton_subset_iff.2 ?_)
      ((ProjectiveSpectrum.le_iff_mem_closure 𝒜 η x).1 (bot_le (a := x.asHomogeneousIdeal)))⟩
    exact (Proj.opensRange_awayι 𝒜 f hf one_pos).ge (show η ∈ Proj.basicOpen 𝒜 f from pair_eq_code_of_equality)
  let u := spec_map_2 (algebraMap (Away 𝒜 f) (Localization.Away f)) ≫ affine_localization_map hf one_pos
  have : QuasiSeparatedSpace (scheme_over_field_2 𝒜).left := inferInstanceAs (QuasiSeparatedSpace (Proj 𝒜))
  have := IsSchemeTheoreticallyDominant.of_isDominant u
  have : GeometricallyIntegral (u ≫ (scheme_over_field_2 𝒜).hom) := by
    rw [Category.assoc, chart_comp_eq_spec_map, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      away_algebra_map_comp_1,
      CommRingCat.ofHom_comp, Spec.map_comp]
    exact geometrically_integral_open_subscheme _ _
  exact geometrically_integral_of_dominant u _

variable {𝒜} {π : MvPolynomial ι K →ₐ[K] A}
  (h : ∀ n a, a ∈ 𝒜 n ↔ ∃ p : MvPolynomial ι K, p.IsHomogeneous n ∧ π p = a)
include h

omit [GradedAlgebra 𝒜] in
theorem projective_var_mem_degree_one (i : ι) : π (X i) ∈ 𝒜 1 := (h _ _).2 ⟨_, isHomogeneous_X K i, rfl⟩

private theorem projective_localization_apply (j : ι) {p : MvPolynomial ι K} {n : ℕ}
    (hp : p.IsHomogeneous n)
    (ha) :
    eval₂ (scalar_to_away 𝒜 _) (fun i => Away.isLocalizationElem (projective_var_mem_degree_one h j)
      (projective_var_mem_degree_one h i)) p =
      Away.mk 𝒜 (projective_var_mem_degree_one h j) n (π p) ha := by
  refine val_injective _ ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (π (X j)))
    (π (X j))).pow n |>.mul_left_cancel ?_)
  refine Eq.trans ?_ (pow_mul_away_mk_1 𝒜 (projective_var_mem_degree_one h j) n _ ha).symm
  rw [← HomogeneousLocalization.algebraMap_apply, eval₂_comp_left,
    ← eval_two_smul_of_is_homogeneous hp, away_algebra_map_comp_1,
    show π p = eval₂ (algebraMap K A) (π ∘ X) p from AlgHom.congr_fun (aeval_unique π) p,
    eval₂_comp_left]
  congr 1
  funext i
  exact (pow_mul_away_mk_1 𝒜 (projective_var_mem_degree_one h j) 1 (π (X i) ^ 1) _).trans
    (congrArg _ (pow_one _)) |>
    (congrArg (· * _) (pow_one _).symm).trans

theorem proper_of_surjective_presentation_1 [Finite ι] (hπ : Function.Surjective π) :
    IsProper (scheme_over_field_2 𝒜).hom := by
  have : Algebra.FiniteType K A := .of_surjective π hπ
  have : IsScalarTower K (𝒜 0) A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FiniteType (𝒜 0) A := .of_restrictScalars_finiteType K _ _
  have : IsClosedImmersion (spec_map_2 (algebraMap K (𝒜 0))) :=
    IsClosedImmersion.spec_of_surjective _ fun a => by
      obtain ⟨p, hp, e⟩ := (h _ _).1 a.2
      rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hp
      exact ⟨_, Subtype.ext ((π.commutes _).symm.trans ((congrArg π hp.symm).trans e))⟩
  have : IsProper (Proj.toSpecZero 𝒜) := inferInstance
  exact inferInstanceAs (IsProper (Proj.toSpecZero 𝒜 ≫ _))

noncomputable def affine_cover_of_surjective (hπ : Function.Surjective π) :
    AffineCoordinateCover (scheme_over_field_2 𝒜) ι where
  U j := affine_localization_map (projective_var_mem_degree_one h j) one_pos ''ᵁ ⊤
  t j i := sections_on_open_image _ (Away.isLocalizationElem (projective_var_mem_degree_one h j)
    (projective_var_mem_degree_one h i))
  vanishing_of_homogeneous_saturation j := (isAffineOpen_top _).image_of_isOpenImmersion _
  cover := by
    simp only [chart_image_top]
    refine Proj.iSup_basicOpen_eq_top' 𝒜 _ (fun i => ⟨1, projective_var_mem_degree_one h i⟩)
      (eq_top_iff.2 fun a _ => ?_)
    obtain ⟨p, rfl⟩ := hπ a
    induction p using MvPolynomial.induction_on with
    | C a => exact (π.commutes a).symm ▸ Subalgebra.algebraMap_mem _ (algebraMap K (𝒜 0) a)
    | add p q hp hq => exact map_add π p q ▸ add_mem (hp trivial) (hq trivial)
    | mul_X p i hp => exact map_mul π p _ ▸ mul_mem (hp trivial) (Algebra.subset_adjoin ⟨i, rfl⟩)
  one j := by
    rw [← map_one (sections_on_open_image _)]
    exact congrArg _ (val_injective _ ((Localization.mk_self
      (⟨_, 1, rfl⟩ : Submonoid.powers (π (X j)))).trans val_one.symm))
  inf i j := by
    refine Eq.trans ?_ (basic_open_eq_immersion_image _ _).symm
    rw [← Proj.awayι_preimage_basicOpen 𝒜 _ one_pos _ one_pos,
      chart_image_top (projective_var_mem_degree_one h i),
      Scheme.Hom.image_top_eq_opensRange]
    exact (Scheme.Hom.image_preimage_eq_opensRange_inf _ _).symm
  mul R _ P i j k hi hj := by
    have m := SetLike.mul_mem_graded (projective_var_mem_degree_one h j) (projective_var_mem_degree_one h i)
    obtain ⟨φ, rfl⟩ := exists_spec_map_factorization_1 (affine_localization_map m two_pos) (P := P) (by
      rw [chart_image_top] at hi hj ⊢
      rw [Proj.basicOpen_mul]
      exact fun x hx => ⟨hj hx, hi hx⟩)
    have k₁ := (le_preimage_and_section_value_spec_map_comp (affine_localization_map (projective_var_mem_degree_one h j) one_pos)
      (φ.comp (awayMap 𝒜 (projective_var_mem_degree_one h i) rfl))).2
    have k₂ := (le_preimage_and_section_value_spec_map_comp (affine_localization_map (projective_var_mem_degree_one h i) one_pos)
      (φ.comp (awayMap 𝒜 (projective_var_mem_degree_one h j) (mul_comm _ _)))).2
    rw [away_map_spec_compatibility _ _ _ _ m two_pos] at k₁ k₂
    refine (k₁ _).trans (Eq.trans ?_ (congrArg₂ (· * ·) (k₁ _) (k₂ _)).symm)
    simp only [RingHom.comp_apply, ← map_mul φ, awayMap_mk]
    refine congrArg _ (val_injective _ ?_)
    simp only [val_mul, Away.val_mk, Localization.mk_mul, Localization.mk_eq_mk_iff,
      Localization.r_iff_exists]
    exact ⟨1, by simp; ring⟩
  gen j s := by
    obtain ⟨z, rfl⟩ := scheme_map_surjective_1 _ s
    obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective 𝒜 (projective_var_mem_degree_one h j) z
    obtain ⟨p, hp, rfl⟩ := (h n a).1 (by simpa using ha)
    refine ⟨p, fun R _ e P hP => ?_⟩
    obtain ⟨φ, rfl, k⟩ := exists_affine_point_of_ring_hom _ _ hP
    refine (k _).trans ?_
    rw [← projective_localization_apply h j hp, eval₂_comp_left]
    exact congrArg (eval₂ _ · p) (funext fun i => (k _).symm)

theorem exists_scheme_point_with_coordinates (hπ : Function.Surjective π)
    (hk : ∀ p n, π p = 0 → π (homogeneousComponent n p) = 0) {R : Type} [CommRing R] (e : K →+* R)
    {y : ι → R} (hy : ∃ j, IsUnit (y j)) :
      (∃ P : spec_over_field e ⟶ scheme_over_field_2 𝒜, (affine_cover_of_surjective h hπ).has_point_coordinates P.left y) ↔
      ∀ (p : MvPolynomial ι K) d, p.IsHomogeneous d → π p = 0 → eval₂ e y p = 0 := by
  constructor
  · rintro ⟨P, j, hP, -, e1⟩ p d hp h0
    obtain ⟨φ, rfl, k⟩ := exists_affine_point_of_ring_hom _ _ hP
    rw [show y = y j • φ ∘ fun i => Away.isLocalizationElem (projective_var_mem_degree_one h j)
      (projective_var_mem_degree_one h i) from
      funext fun i => (e1 i).trans (congrArg _ (k _)), eval_two_smul_of_is_homogeneous hp,
        ← eval₂_comp_left,
      projective_localization_apply h j hp (h0 ▸ zero_mem _),
        show Away.mk _ _ _ _ _ = 0 from val_injective _ (by
        simp [h0, Localization.mk_zero]), map_zero, mul_zero]
  · intro H
    obtain ⟨j, hj⟩ := hy
    let ψ : A →+* R := π.toRingHom.liftOfSurjective hπ ⟨eval₂Hom e y, fun p hp => by
      rw [RingHom.mem_ker, ← sum_homogeneousComponent p, map_sum]
      exact Finset.sum_eq_zero fun n _ => H _ n (homogeneousComponent_isHomogeneous n p)
        (hk p n hp)⟩
    have hψ : ∀ p, ψ (π p) = eval₂ e y p := RingHom.liftOfSurjective_comp_apply _ _ _
    have u : IsUnit (ψ (π (X j))) := by rwa [hψ, eval₂_X]
    let l := IsLocalization.Away.lift (S := Localization.Away (π (X j))) _ u
    let φ := l.comp (algebraMap (Away 𝒜 (π (X j))) _)
    have k := le_preimage_and_section_value_spec_map_comp (affine_localization_map (projective_var_mem_degree_one h j) one_pos) φ
    refine ⟨Over.homMk (spec_map_2 φ ≫ affine_localization_map (projective_var_mem_degree_one h j) one_pos) ?_, j,
      k.1, hj,
      fun i => Eq.trans ?_ (congrArg _ (k.2 _).symm)⟩
    · refine (Category.assoc _ _ _).trans ?_
      rw [chart_comp_eq_spec_map, ← Spec.map_comp, ← CommRingCat.ofHom_comp, RingHom.comp_assoc,
        away_algebra_map_comp_1,
        ← RingHom.comp_assoc, IsLocalization.Away.lift_comp]
      exact congrArg spec_map_2 (RingHom.ext fun a =>
        (congrArg ψ (π.commutes a).symm).trans ((hψ _).trans (eval₂_C _ _ _)))
    · have := congrArg l (pow_mul_away_mk_1 𝒜 (projective_var_mem_degree_one h j) 1 (π (X i) ^ 1)
        (by simpa using projective_var_mem_degree_one h i))
      simp only [map_mul, pow_one, l, IsLocalization.Away.lift_eq, hψ, eval₂_X] at this
      simpa [φ, l, Away.isLocalizationElem] using this.symm

end ExplicitBounds_1.SchemeModel

end

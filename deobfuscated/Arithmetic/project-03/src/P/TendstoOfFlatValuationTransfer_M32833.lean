import P.FrobeniusScalingOfPowMemSubring_M11475

noncomputable section

namespace w_arith.AbelianHeights_1.WeierstrassModelHeights

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField Neron_1

namespace Tangent_1

open IsLocalRing

lemma spec_to_local_ring_equiv_comp {X : Scheme.{0}} {A B : CommRingCat.{0}} [IsLocalRing A] [IsLocalRing B]
    (π : A ⟶ B) [IsLocalHom π.hom] (f : Spec A ⟶ X) :
    SpecToEquivOfLocalRing X B (Spec.map π ≫ f) =
      ⟨f (closedPoint A), Scheme.stalkClosedPointTo f ≫ π, by
        rw [CommRingCat.hom_comp]; infer_instance⟩ := by
  rw [← Equiv.eq_symm_apply, SpecToEquivOfLocalRing_symm_apply, Spec.map_comp,
    Category.assoc, Scheme.Spec_stalkClosedPointTo_fromSpecStalk]

lemma spec_hom_ext_of_jointly_injective {X : Scheme.{0}} {A B₁ B₂ : CommRingCat.{0}} [IsLocalRing A] [IsLocalRing B₁]
    [IsLocalRing B₂] (π₁ : A ⟶ B₁) (π₂ : A ⟶ B₂) [IsLocalHom π₁.hom] [IsLocalHom π₂.hom]
    (hπ : ∀ a b : A, π₁ a = π₁ b → π₂ a = π₂ b → a = b) {f g : Spec A ⟶ X}
    (h₁ : Spec.map π₁ ≫ f = Spec.map π₁ ≫ g) (h₂ : Spec.map π₂ ≫ f = Spec.map π₂ ≫ g) :
    f = g := by
  have e₁ := congrArg (SpecToEquivOfLocalRing X B₁) h₁
  have e₂ := congrArg (SpecToEquivOfLocalRing X B₂) h₂
  rw [spec_to_local_ring_equiv_comp, spec_to_local_ring_equiv_comp, SpecToEquivOfLocalRing_eq_iff] at e₁ e₂
  obtain ⟨hx, k₁⟩ := e₁
  obtain ⟨_, k₂⟩ := e₂
  apply (SpecToEquivOfLocalRing X A).injective
  rw [SpecToEquivOfLocalRing_eq_iff]
  refine ⟨hx, ?_⟩
  ext a
  apply hπ
  · have h := congrArg (fun φ => CommRingCat.Hom.hom φ a) k₁
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h ⊢
    exact h
  · have h := congrArg (fun φ => CommRingCat.Hom.hom φ a) k₂
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h ⊢
    exact h

variable (k K : Type) [CommRing k] [Field K] [Algebra k K]

instance local_ring_square_zero_pair : IsLocalRing (TrivSqZeroExt K (K × K)) :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => by
    simp only [TrivSqZeroExt.isUnit_iff_isUnit_fst, TrivSqZeroExt.fst_sub,
      TrivSqZeroExt.fst_one, isUnit_iff_ne_zero]
    by_cases h : x.fst = 0 <;> simp [h]

abbrev exists_map_of_cone_preserving {M N : Type} [AddCommGroup M] [Module K M] [Module Kᵐᵒᵖ M] [IsCentralScalar K M]
    [Module k M] [IsScalarTower k K M] [AddCommGroup N] [Module K N] [Module Kᵐᵒᵖ N]
    [IsCentralScalar K N] [Module k N] [IsScalarTower k K N] (f : M →ₗ[K] N) :
    TrivSqZeroExt K M →ₐ[k] TrivSqZeroExt K N :=
  (TrivSqZeroExt.map f).restrictScalars k

section maps

variable {M N P : Type} [AddCommGroup M] [Module K M] [Module Kᵐᵒᵖ M] [IsCentralScalar K M]
  [Module k M] [IsScalarTower k K M] [AddCommGroup N] [Module K N] [Module Kᵐᵒᵖ N]
  [IsCentralScalar K N] [Module k N] [IsScalarTower k K N] [AddCommGroup P] [Module K P]
  [Module Kᵐᵒᵖ P] [IsCentralScalar K P] [Module k P] [IsScalarTower k K P]

lemma square_zero_map_comp (f : M →ₗ[K] N) (g : N →ₗ[K] P) : (exists_map_of_cone_preserving k K g).comp (exists_map_of_cone_preserving k K f) = exists_map_of_cone_preserving k K (g ∘ₗ f) :=
  AlgHom.ext fun x => TrivSqZeroExt.ext (by simp) (by simp)

lemma comp_eq_id_of_mul_eq_one : exists_map_of_cone_preserving k K (LinearMap.id : M →ₗ[K] M) = AlgHom.id k _ :=
  AlgHom.ext fun x => TrivSqZeroExt.ext (by simp) (by simp)

lemma square_zero_map_zero : exists_map_of_cone_preserving k K (0 : M →ₗ[K] N) =
    (TrivSqZeroExt.inlAlgHom k K N).comp (TrivSqZeroExt.fstHom k K M) :=
  AlgHom.ext fun x => TrivSqZeroExt.ext (by simp) (by simp)

instance is_local_hom_triv_sq_zero_ext_map (f : M →ₗ[K] N) :
    IsLocalHom ((exists_map_of_cone_preserving k K f : TrivSqZeroExt K M →ₐ[k] TrivSqZeroExt K N) :
      TrivSqZeroExt K M →+* TrivSqZeroExt K N) :=
  ⟨fun x hx => by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst] at hx ⊢
    simpa using hx⟩

end maps

lemma spec_map_comp_2 {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra k R]
    [Algebra k S] [Algebra k T] (ψ : R →ₐ[k] S) (χ : S →ₐ[k] T) :
    specMap_1 (χ.comp ψ) = specMap_1 χ ≫ specMap_1 ψ := by
  ext1
  simp [specMap_1, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

lemma spec_map_id {R : Type} [CommRing R] [Algebra k R] : specMap_1 (AlgHom.id k R) = 𝟙 _ := by
  ext1
  simp [specMap_1]

lemma square_zero_hom_ext {X : Over (Spec (.of k))} {f g : spec k (TrivSqZeroExt K (K × K)) ⟶ X}
    (h₁ : specMap_1 (exists_map_of_cone_preserving k K (LinearMap.fst K K K)) ≫ f = specMap_1 (exists_map_of_cone_preserving k K (LinearMap.fst K K K)) ≫ g)
    (h₂ : specMap_1 (exists_map_of_cone_preserving k K (LinearMap.snd K K K)) ≫ f = specMap_1 (exists_map_of_cone_preserving k K (LinearMap.snd K K K)) ≫ g) :
    f = g := by
  ext1
  let π₁ : CommRingCat.of (TrivSqZeroExt K (K × K)) ⟶ CommRingCat.of (DualNumber K) :=
    CommRingCat.ofHom ((exists_map_of_cone_preserving k K (LinearMap.fst K K K) : _ →ₐ[k] DualNumber K) : _ →+* DualNumber K)
  let π₂ : CommRingCat.of (TrivSqZeroExt K (K × K)) ⟶ CommRingCat.of (DualNumber K) :=
    CommRingCat.ofHom ((exists_map_of_cone_preserving k K (LinearMap.snd K K K) : _ →ₐ[k] DualNumber K) : _ →+* DualNumber K)
  have i₁ : IsLocalHom π₁.hom := is_local_hom_triv_sq_zero_ext_map k K _
  have i₂ : IsLocalHom π₂.hom := is_local_hom_triv_sq_zero_ext_map k K _
  refine spec_hom_ext_of_jointly_injective π₁ π₂ ?_ ?_ ?_
  · intro a b ha hb
    have e₁ := congrArg TrivSqZeroExt.fst ha
    have e₂ := congrArg TrivSqZeroExt.snd ha
    have e₃ := congrArg TrivSqZeroExt.snd hb
    simp [π₁, π₂] at e₁ e₂ e₃
    exact TrivSqZeroExt.ext e₁ (Prod.ext e₂ e₃)
  · have h := congrArg CommaMorphism.left h₁
    simp only [specMap_1, Over.comp_left, Over.homMk_left] at h
    exact h
  · have h := congrArg CommaMorphism.left h₂
    simp only [specMap_1, Over.comp_left, Over.homMk_left] at h
    exact h

lemma pull {X : Over (Spec (.of k))} {M N P : Type} [AddCommGroup M] [Module K M]
    [Module Kᵐᵒᵖ M] [IsCentralScalar K M] [Module k M] [IsScalarTower k K M] [AddCommGroup N]
    [Module K N] [Module Kᵐᵒᵖ N] [IsCentralScalar K N] [Module k N] [IsScalarTower k K N]
    [AddCommGroup P] [Module K P] [Module Kᵐᵒᵖ P] [IsCentralScalar K P] [Module k P]
    [IsScalarTower k K P] (f : M →ₗ[K] N) (g : N →ₗ[K] P) (v : spec k (TrivSqZeroExt K M) ⟶ X) :
    specMap_1 (exists_map_of_cone_preserving k K g) ≫ specMap_1 (exists_map_of_cone_preserving k K f) ≫ v = specMap_1 (exists_map_of_cone_preserving k K (g ∘ₗ f)) ≫ v := by
  rw [← Category.assoc, ← spec_map_comp_2, square_zero_map_comp]

section point

variable {k K} (G : affine_group_type k) (v : spec k (DualNumber K) ⟶ G.X)

lemma tendsto_of_flat_valuation_transfer : specMap_1 (exists_map_of_cone_preserving k K (LinearMap.id : K →ₗ[K] K)) ≫ v = v := by
  rw [comp_eq_id_of_mul_eq_one, spec_map_id, Category.id_comp]

variable (wed_100 : specMap_1 (TrivSqZeroExt.fstHom k K K) ≫ v = 1)
include wed_100

lemma frobenius_lift_approximation : specMap_1 (exists_map_of_cone_preserving k K (0 : K →ₗ[K] K)) ≫ v = 1 := by
  rw [square_zero_map_zero, spec_map_comp_2, Category.assoc, wed_100, MonObj.comp_one]

lemma add (c d : K) : specMap_1 (exists_map_of_cone_preserving k K ((c + d) • LinearMap.id : K →ₗ[K] K)) ≫ v =
    (specMap_1 (exists_map_of_cone_preserving k K (c • LinearMap.id : K →ₗ[K] K)) ≫ v) *
      (specMap_1 (exists_map_of_cone_preserving k K (d • LinearMap.id : K →ₗ[K] K)) ≫ v) := by
  have key : specMap_1 (exists_map_of_cone_preserving k K (LinearMap.prod LinearMap.id LinearMap.id)) ≫ v =
      (specMap_1 (exists_map_of_cone_preserving k K (LinearMap.inl K K K)) ≫ v) *
        (specMap_1 (exists_map_of_cone_preserving k K (LinearMap.inr K K K)) ≫ v) := by
    apply square_zero_hom_ext
    · rw [MonObj.comp_mul, pull, pull, pull]
      have e₁ : LinearMap.fst K K K ∘ₗ LinearMap.prod LinearMap.id LinearMap.id = LinearMap.id := by
        ext; simp
      have e₂ : LinearMap.fst K K K ∘ₗ LinearMap.inl K K K = LinearMap.id := by ext; simp
      have e₃ : LinearMap.fst K K K ∘ₗ LinearMap.inr K K K = 0 := by ext; simp
      rw [e₁, e₂, e₃, tendsto_of_flat_valuation_transfer, frobenius_lift_approximation G v wed_100, _root_.mul_one]
    · rw [MonObj.comp_mul, pull, pull, pull]
      have e₁ : LinearMap.snd K K K ∘ₗ LinearMap.prod LinearMap.id LinearMap.id = LinearMap.id := by
        ext; simp
      have e₂ : LinearMap.snd K K K ∘ₗ LinearMap.inl K K K = 0 := by ext; simp
      have e₃ : LinearMap.snd K K K ∘ₗ LinearMap.inr K K K = LinearMap.id := by ext; simp
      rw [e₁, e₂, e₃, tendsto_of_flat_valuation_transfer, frobenius_lift_approximation G v wed_100, _root_.one_mul]
  have h := congrArg
    (specMap_1 (exists_map_of_cone_preserving k K (LinearMap.coprod (c • LinearMap.id) (d • LinearMap.id) : K × K →ₗ[K] K)) ≫ ·)
    key
  simp only [MonObj.comp_mul, pull] at h
  have f₁ : LinearMap.coprod (c • LinearMap.id) (d • LinearMap.id) ∘ₗ
      LinearMap.prod LinearMap.id LinearMap.id = (c + d) • (LinearMap.id : K →ₗ[K] K) := by
    ext; simp [add_smul]
  have f₂ : LinearMap.coprod (c • LinearMap.id) (d • LinearMap.id) ∘ₗ LinearMap.inl K K K =
      c • (LinearMap.id : K →ₗ[K] K) := by ext; simp
  have f₃ : LinearMap.coprod (c • LinearMap.id) (d • LinearMap.id) ∘ₗ LinearMap.inr K K K =
      d • (LinearMap.id : K →ₗ[K] K) := by ext; simp
  rwa [f₁, f₂, f₃] at h

lemma pow (n : ℕ) : specMap_1 (exists_map_of_cone_preserving k K ((n : K) • LinearMap.id : K →ₗ[K] K)) ≫ v = v ^ n := by
  induction n with
  | zero => simpa using frobenius_lift_approximation G v wed_100
  | succ n ih => rw [Nat.cast_succ, add G v wed_100, ih, one_smul, tendsto_of_flat_valuation_transfer, pow_succ]

end point

end Tangent_1

theorem tangent_of_radical_and_chart_polynomial : Tangent_1 := by
  intro k K _ _ _ G n v hn wed_100 h_loc_21870
  have h := Tangent_1.pow G v wed_100 n
  rw [h_loc_21870] at h
  have e : ((n : K)⁻¹ • LinearMap.id) ∘ₗ ((n : K) • LinearMap.id) = (LinearMap.id : K →ₗ[K] K) := by
    ext; simp [hn]
  rw [← Tangent_1.tendsto_of_flat_valuation_transfer G v, ← e, ← Tangent_1.pull, h, MonObj.comp_one]

end w_arith.AbelianHeights_1.WeierstrassModelHeights

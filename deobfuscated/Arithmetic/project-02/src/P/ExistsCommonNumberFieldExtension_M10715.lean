import P.EtaleSolutionUpperTriangular_M83323
import P.ConeConditionOfPrimeWindows_M38255

namespace AbelianSetting_1.SemiAbelianExtension

open CategoryTheory AlgebraicGeometry MonObj MvPolynomial Corollaries_1.LogCotangent_1 Limits

noncomputable section

namespace arithmetic_geometry_condition_2

variable {K : Ground_1} {r : ℕ} {κ : Type} {ρ : κ → MvPolynomial (Fin (r + 1)) K} {G : SemiAbelianExtension K}
  {T : PolynomialGroupFunctor ρ}

section Ideal

variable {R S A L : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [CommRing A] [Algebra K A]
  [Field L] [Algebra K L]

def chart_vanishing_ideal_1 (P : T.WittCoordinateLift R) (j : Fin (r + 1)) : Ideal R := (T.isOpen P j).choose

theorem exists_etale_solution_iff_map_eq_top (P : T.WittCoordinateLift R) (j : Fin (r + 1)) (f : R →ₐ[K] S) :
    (∃ y, T.EtaleSolution (T.map f P) j y) ↔ (chart_vanishing_ideal_1 P j).map f = ⊤ :=
  (T.isOpen P j).choose_spec S f

theorem fiber_iff_exists_etale_solution (P : T.WittCoordinateLift R) (j : Fin (r + 1)) : (∃ y, T.EtaleSolution P j y) ↔ chart_vanishing_ideal_1 P j = ⊤ := by
  have h := exists_etale_solution_iff_map_eq_top P j (AlgHom.id K R)
  have e : (chart_vanishing_ideal_1 P j).map (AlgHom.id K R) = chart_vanishing_ideal_1 P j :=
    le_antisymm (Ideal.map_le_iff_le_comap.2 fun x hx => hx) fun x hx => Ideal.mem_map_of_mem _ hx
  rwa [T.map_id, e] at h

theorem map_ideal_eq_top_iff_not_le_ker (φ : R →ₐ[K] L) (I : Ideal R) : I.map φ = ⊤ ↔ ¬ I ≤ RingHom.ker φ := by
  rw [← Ideal.map_eq_bot_iff_le_ker]
  rcases (I.map φ).eq_bot_or_top with h | h <;> simp [h]

theorem chart_matrix_kernel_eq (w : Ideal A) [w.IsPrime] :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (φ : A →ₐ[K] L), RingHom.ker φ = w := by
  letI : Algebra K w.ResidueField := ((algebraMap A w.ResidueField).comp (algebraMap K A)).toAlgebra
  exact ⟨w.ResidueField, inferInstance, inferInstance,
    { algebraMap A w.ResidueField with commutes' := fun _ => rfl }, Ideal.ker_algebraMap_residueField w⟩

theorem chart_noncontainment_iff {P : T.WittCoordinateLift R} {Q : T.WittCoordinateLift S} (g : R →ₐ[K] A) (h : S →ₐ[K] A)
    (e : T.map g P = T.map h Q) (j : Fin (r + 1)) (w : Ideal A) [w.IsPrime] :
    ¬ chart_vanishing_ideal_1 P j ≤ w.comap g ↔ ¬ chart_vanishing_ideal_1 Q j ≤ w.comap h := by
  obtain ⟨L, _, _, φ, hφ⟩ := chart_matrix_kernel_eq (K := K) w
  have k : ∀ {B : Type} [CommRing B] [Algebra K B] (f : B →ₐ[K] A), RingHom.ker (φ.comp f) = w.comap f := by
    intro B _ _ f
    ext x
    simp [RingHom.mem_ker, ← hφ]
  rw [← k, ← k, ← map_ideal_eq_top_iff_not_le_ker, ← map_ideal_eq_top_iff_not_le_ker, ← exists_etale_solution_iff_map_eq_top, ← exists_etale_solution_iff_map_eq_top,
    ← T.map_map, ← T.map_map, e]

end Ideal

theorem exists_affine_spec_preimage {Z : Scheme} (z : Z) :
    ∃ (V : Z.Opens) (hV : IsAffineOpen V) (w : Spec Γ(Z, V)), hV.fromSpec w = z := by
  obtain ⟨V, hV, hz, -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.1 Z.isBasis_affineOpens)
    (show z ∈ (⊤ : Z.Opens) from trivial)
  have hV' : IsAffineOpen V := hV
  have : z ∈ Set.range hV'.fromSpec := by
    rw [hV'.range_fromSpec]
    exact hz
  obtain ⟨w, hw⟩ := this
  exact ⟨V, hV', w, hw⟩

theorem spec_preimage_compatibility {k : Type} [CommRing k] {A : CommRingCat} {R S : Type} [CommRing R] [CommRing S]
    (a : Spec A ⟶ Spec (.of R)) (b : Spec A ⟶ Spec (.of S)) (f : k →+* R) (f' : k →+* S)
    (h : a ≫ specMap_1 f = b ≫ specMap_1 f') : (Spec.preimage a).hom.comp f = (Spec.preimage b).hom.comp f' := by
  rw [← Spec.map_preimage a, ← Spec.map_preimage b, specMap_1, specMap_1, ← Spec.map_comp, ← Spec.map_comp] at h
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)

variable (ψ : ∀ (R : Type) [CommRing R] [Algebra K R], T.WittCoordinateLift R ≃+ Additive (Over.mk (specMap_1 (algebraMap K R)) ⟶ G.X))

theorem affine_point_pullback_compatibility (hψ : ring_relation_condition T ψ) {R S : Type} [CommRing R] [Algebra K R] [CommRing S]
    [Algebra K S] (P : T.WittCoordinateLift R) (Q : T.WittCoordinateLift S) {Z : Scheme} (f₁ : Z ⟶ Spec (.of R)) (f₂ : Z ⟶ Spec (.of S))
    (hf : f₁ ≫ (ψ R P).toMul.left = f₂ ≫ (ψ S Q).toMul.left) (z : Z) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A) (g : R →ₐ[K] A) (h : S →ₐ[K] A) (w : PrimeSpectrum A),
      T.map g P = T.map h Q ∧ w.asIdeal.comap g = (f₁ z).asIdeal ∧ w.asIdeal.comap h = (f₂ z).asIdeal := by
  obtain ⟨V, hV, w, hw⟩ := exists_affine_spec_preimage z
  letI : Algebra K Γ(Z, V) := ((Spec.preimage (hV.fromSpec ≫ f₁)).hom.comp (algebraMap K R)).toAlgebra
  have hab : (hV.fromSpec ≫ f₁) ≫ (ψ R P).toMul.left = (hV.fromSpec ≫ f₂) ≫ (ψ S Q).toMul.left := by
    rw [Category.assoc, Category.assoc, hf]
  have hc : (Spec.preimage (hV.fromSpec ≫ f₂)).hom.comp (algebraMap K S) =
      (Spec.preimage (hV.fromSpec ≫ f₁)).hom.comp (algebraMap K R) := by
    refine (spec_preimage_compatibility _ _ _ _ ?_).symm
    have e₁ := Over.w (ψ R P).toMul
    have e₂ := Over.w (ψ S Q).toMul
    simp only [Over.mk_hom] at e₁ e₂
    rw [← e₁, ← e₂, ← Category.assoc, hab, Category.assoc]
  let g : R →ₐ[K] Γ(Z, V) := { (Spec.preimage (hV.fromSpec ≫ f₁)).hom with commutes' := fun _ => rfl }
  let h : S →ₐ[K] Γ(Z, V) :=
    { (Spec.preimage (hV.fromSpec ≫ f₂)).hom with commutes' := fun x => congrArg (· x) hc }
  have ga : specMap_1 (g : R →+* Γ(Z, V)) = hV.fromSpec ≫ f₁ := Spec.map_preimage _
  have hb : specMap_1 (h : S →+* Γ(Z, V)) = hV.fromSpec ≫ f₂ := Spec.map_preimage _
  refine ⟨Γ(Z, V), inferInstance, inferInstance, g, h, w, witt_lift_ext_left (ψ := ψ) ?_, ?_, ?_⟩
  · rw [hψ, hψ, ga, hb, hab]
  · have e : (hV.fromSpec ≫ f₁) w = f₁ z := by rw [Scheme.Hom.comp_apply, hw]
    rw [← ga] at e
    exact congrArg PrimeSpectrum.asIdeal e
  · have e : (hV.fromSpec ≫ f₂) w = f₂ z := by rw [Scheme.Hom.comp_apply, hw]
    rw [← hb] at e
    exact congrArg PrimeSpectrum.asIdeal e

theorem exists_common_number_field_extension (hψ : ring_relation_condition T ψ) {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    (P : T.WittCoordinateLift R) (Q : T.WittCoordinateLift S) (p : Spec (.of R)) (q : Spec (.of S))
    (hpq : (ψ R P).toMul.left p = (ψ S Q).toMul.left q) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A) (g : R →ₐ[K] A) (h : S →ₐ[K] A) (w : PrimeSpectrum A),
      T.map g P = T.map h Q ∧ w.asIdeal.comap g = p.asIdeal ∧ w.asIdeal.comap h = q.asIdeal := by
  obtain ⟨z, coordinate_height_bound_one, hz2⟩ := Scheme.Pullback.exists_preimage_pullback p q hpq
  have := affine_point_pullback_compatibility ψ hψ P Q _ _ pullback.condition z
  rwa [coordinate_height_bound_one, hz2] at this

def coordinate_chart_locus (j : Fin (r + 1)) : Set G.X.left :=
  {x | ∃ (R : Type) (_ : CommRing R) (_ : Algebra K R) (P : T.WittCoordinateLift R) (p : Spec (.of R)),
    (ψ R P).toMul.left p = x ∧ ¬ chart_vanishing_ideal_1 P j ≤ p.asIdeal}

variable {ψ}

theorem mem_chart_iff_not_le (hψ : ring_relation_condition T ψ) {R : Type} [CommRing R] [Algebra K R] (P : T.WittCoordinateLift R) (j : Fin (r + 1))
    (p : Spec (.of R)) : (ψ R P).toMul.left p ∈ coordinate_chart_locus ψ j ↔ ¬ chart_vanishing_ideal_1 P j ≤ p.asIdeal := by
  refine ⟨fun ⟨S, _, _, Q, q, hq, hQ⟩ => ?_, fun h => ⟨R, _, _, P, p, rfl, h⟩⟩
  obtain ⟨A, _, _, g, h, w, e, hg, hh⟩ := exists_common_number_field_extension ψ hψ Q P q p hq
  rw [← hg] at hQ
  rw [← hh]
  exact (chart_noncontainment_iff g h e j w.asIdeal).1 hQ

def filtered_witt_construction {R : Type} [CommRing R] [Algebra K R] (P : Spec (.of R) ⟶ G.X.left)
    (hP : P ≫ G.X.hom = specMap_1 (algebraMap K R)) : T.WittCoordinateLift R :=
  (ψ R).symm (.ofMul (Over.homMk P hP))

theorem filtered_witt_construction_compatibility {R : Type} [CommRing R] [Algebra K R] (P : Spec (.of R) ⟶ G.X.left)
    (hP : P ≫ G.X.hom = specMap_1 (algebraMap K R)) : (ψ R (filtered_witt_construction (ψ := ψ) P hP)).toMul.left = P := by
  simp [filtered_witt_construction]

abbrev point_algebra {A : CommRingCat} (P : Spec A ⟶ G.X.left) : Algebra K A :=
  (Spec.preimage (P ≫ G.X.hom)).hom.toAlgebra

theorem point_algebra_compatibility {A : CommRingCat} (P : Spec A ⟶ G.X.left) :
    letI := point_algebra P
    P ≫ G.X.hom = specMap_1 (algebraMap K A) :=
  (Spec.map_preimage _).symm

theorem is_open_chart_locus (hψ : ring_relation_condition T ψ) (j : Fin (r + 1)) : IsOpen (coordinate_chart_locus (G := G) ψ j) := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨V, hV, w, rfl⟩ := exists_affine_spec_preimage x
  letI := point_algebra hV.fromSpec
  set P : T.WittCoordinateLift Γ(G.X.left, V) := filtered_witt_construction hV.fromSpec (point_algebra_compatibility hV.fromSpec)
  have hP : (ψ _ P).toMul.left = hV.fromSpec := filtered_witt_construction_compatibility _ _
  refine ⟨hV.fromSpec '' (PrimeSpectrum.zeroLocus (chart_vanishing_ideal_1 P j : Set Γ(G.X.left, V)))ᶜ, ?_,
    hV.fromSpec.isOpenEmbedding.isOpenMap _ (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    rw [← hP]
    exact (mem_chart_iff_not_le hψ P j q).2 hq
  · refine ⟨w, ?_, rfl⟩
    rw [← hP] at hx
    exact (mem_chart_iff_not_le hψ P j w).1 hx

def coordinate_open (hψ : ring_relation_condition T ψ) (j : Fin (r + 1)) : G.X.left.Opens := ⟨coordinate_chart_locus ψ j, is_open_chart_locus hψ j⟩

theorem coordinate_open_iff_etale_solution (hψ : ring_relation_condition T ψ) {R : Type} [CommRing R] [Algebra K R] (P : T.WittCoordinateLift R)
    (j : Fin (r + 1)) : ⊤ ≤ (ψ R P).toMul.left ⁻¹ᵁ coordinate_open hψ j ↔ ∃ y, T.EtaleSolution P j y := by
  rw [fiber_iff_exists_etale_solution]
  constructor
  · intro h
    by_contra eva_108
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ eva_108
    exact (mem_chart_iff_not_le hψ P j ⟨M, hM.isPrime⟩).1 (h (show (⟨M, hM.isPrime⟩ : Spec (.of R)) ∈ ⊤ from trivial)) hle
  · intro h p _
    exact (mem_chart_iff_not_le hψ P j p).2 fun hle => p.2.ne_top (top_le_iff.1 (h ▸ hle))

end arithmetic_geometry_condition_2

end

end AbelianSetting_1.SemiAbelianExtension

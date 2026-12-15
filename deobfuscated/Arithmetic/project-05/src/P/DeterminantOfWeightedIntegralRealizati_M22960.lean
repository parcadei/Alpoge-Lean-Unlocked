module

public import P.EtaleCoordinateChart_M09024
public import P.ExistsPrimeUnderLe_M87193
public import P.DomainLocalizationOfEtale_M84185

@[expose] public section

noncomputable section

namespace w_arith.V.SchemeSetting_1

open MvPolynomial w_arith.V.EffectiveForm_1

variable {K : Type} [Field K]

namespace EtaleCoordinateChart

private theorem derivation_aeval_int_polynomial {R M σ : Type} [CommRing R] [Algebra R K] [AddCommGroup M]
    [Module K M] [Module R M] [Fintype σ] (D : Derivation R K M) (z : σ → K)
    (q : MvPolynomial σ ℤ) :
    D (aeval z q) = ∑ l, aeval z (pderiv l q) • D (z l) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C c =>
    simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_smul]
  | mul_X p i hp =>
    have e : ∀ l, aeval z (pderiv l (p * X i)) • D (z l) =
        z i • (aeval z (pderiv l p) • D (z l)) +
          (if l = i then aeval z p • D (z i) else 0) := by
      intro l
      rw [Derivation.leibniz, pderiv_X]
      by_cases h : l = i
      · subst h; simp [add_smul, mul_smul, add_comm]
      · simp [h, mul_smul]
    rw [Finset.sum_congr rfl fun l _ => e l, Finset.sum_add_distrib, ← Finset.smul_sum, ← hp,
      Finset.sum_ite_eq']
    simp [Derivation.leibniz, add_comm]

theorem aeval_int_mem_valuation_subring_2 {σ : Type} {B : Subring K} (z : σ → K) (hz : ∀ m, z m ∈ B)
    (p : MvPolynomial σ ℤ) : aeval z p ∈ B := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simpa using B.add_mem hp hq
  | mul_X p m hp => simpa using B.mul_mem hp (hz m)


variable [CharZero K] {n : ℕ} {y : Fin 0 → K}

def etale_jacobian_matrix (A : EtaleCoordinateChart y n) :
    Matrix (Fin A.s) (Fin A.s) (MvPolynomial (Fin 0 ⊕ Fin n ⊕ Fin A.s) ℤ) :=
  Matrix.of fun i j => pderiv (.inr (.inr j)) (A.ρ i)

def chart_coordinate_polynomial (A : EtaleCoordinateChart y n) (j : Fin A.s) (l : Fin n) :
    MvPolynomial (Fin 0 ⊕ Fin n ⊕ Fin A.s) ℤ :=
  -(A.inv * ∑ i, (etale_jacobian_matrix A).adjugate j i * pderiv (.inr (.inl l)) (A.ρ i))

theorem derivation_dependent_coordinate {R M : Type} [CommRing R] [Algebra R K] [AddCommGroup M]
    [Module K M] [Module R M] (D : Derivation R K M) (A : EtaleCoordinateChart y n) (j : Fin A.s) :
    D (A.x (.inr j)) =
      ∑ l, aeval (Sum.elim y A.x) (chart_coordinate_polynomial A j l) • D (A.x (.inl l)) := by
  set z := Sum.elim y A.x
  set J : Matrix (Fin A.s) (Fin A.s) K := (aeval z).toRingHom.mapMatrix (etale_jacobian_matrix A)
  have height_bihomogeneous_le : ∀ i, ∑ j', J i j' • D (A.x (.inr j')) =
      -∑ l, aeval z (pderiv (.inr (.inl l)) (A.ρ i)) • D (A.x (.inl l)) := by
    intro i
    have h := derivation_aeval_int_polynomial D z (A.ρ i)
    rw [A.root i, map_zero, Fintype.sum_sum_type, Fintype.sum_sum_type] at h
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add] at h
    rw [eq_neg_iff_add_eq_zero, add_comm]
    simpa [J, z, etale_jacobian_matrix] using h.symm
  have dif_105 : aeval z A.inv * J.det = 1 := by
    have h := A.unit
    rw [map_mul] at h
    rw [← h, show J.det = aeval z (etale_jacobian_matrix A).det from
      (RingHom.map_det (aeval z).toRingHom (etale_jacobian_matrix A)).symm]
    rfl
  have hadj : ∀ j i, aeval z ((etale_jacobian_matrix A).adjugate j i) = J.adjugate j i := by
    intro j i
    rw [show J.adjugate = (aeval z).toRingHom.mapMatrix (etale_jacobian_matrix A).adjugate from
      (RingHom.map_adjugate _ _).symm]
    rfl
  have h_loc_23588 : J.det • D (A.x (.inr j)) = ∑ i, J.adjugate j i •
      -∑ l, aeval z (pderiv (.inr (.inl l)) (A.ρ i)) • D (A.x (.inl l)) := by
    simp_rw [← height_bihomogeneous_le, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, ← Matrix.mul_apply, Matrix.adjugate_mul, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_smul, zero_smul]
    simp
  calc D (A.x (.inr j)) = aeval z A.inv • (J.det • D (A.x (.inr j))) := by
        rw [smul_smul, dif_105, one_smul]
    _ = _ := by
        rw [h_loc_23588]
        simp only [chart_coordinate_polynomial, map_neg, map_mul, map_sum, hadj, Finset.smul_sum, smul_neg,
          Finset.sum_neg_distrib, smul_smul, neg_smul, Finset.mul_sum, Finset.sum_smul]
        rw [Finset.sum_comm]

theorem mem_subfield_of_gen_eq_top {ι : Type} {x : ι → K} (h : gen x = ⊤) (F : Subfield K)
    (hF : ∀ i, x i ∈ F) (w : K) : w ∈ F := by
  let F' : IntermediateField ℚ K :=
    { F with algebraMap_mem' := fun q => by simp }
  have hle : gen x ≤ F' := IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact hF i)
  exact hle (h ▸ IntermediateField.mem_top)

private def derivation_preimage_subfield {R M : Type} [CommRing R] [Algebra R K] [AddCommGroup M]
    [Module K M] [Module R M] (D : Derivation R K M) (V : Submodule K M) : Subfield K where
  carrier := {w | D w ∈ V}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Derivation.leibniz] at *
    exact V.add_mem (V.smul_mem _ hb) (V.smul_mem _ ha)
  one_mem' := by simp
  add_mem' ha hb := by
    simp only [Set.mem_ofPred_eq, map_add] at *
    exact V.add_mem ha hb
  zero_mem' := by simp
  neg_mem' ha := by
    simp only [Set.mem_ofPred_eq, map_neg] at *
    exact V.neg_mem ha
  inv_mem' a ha := by
    simp only [Set.mem_ofPred_eq, Derivation.leibniz_inv] at *
    exact V.smul_mem _ ha


section Independent

open scoped IntermediateField.algebraAdjoinAdjoin

variable {k : Type} [Field k] [Algebra k K]

private theorem relative_differential_eq_zero (A : EtaleCoordinateChart y n) (w : K) :
    KaehlerDifferential.D (IntermediateField.adjoin k (Set.range fun l => A.x (.inl l))) K w =
      0 := by
  set L := IntermediateField.adjoin k (Set.range fun l => A.x (.inl l))
  have hu : ∀ l, KaehlerDifferential.D L K (A.x (.inl l)) = 0 := fun l =>
    (KaehlerDifferential.D L K).map_algebraMap
      (⟨A.x (.inl l), IntermediateField.subset_adjoin k _ ⟨l, rfl⟩⟩ : L)
  have hmem := mem_subfield_of_gen_eq_top A.top (derivation_preimage_subfield (KaehlerDifferential.D L K) ⊥) ?_ w
  · exact (Submodule.mem_bot K).mp hmem
  rintro (i | m)
  · exact i.elim0
  · change KaehlerDifferential.D L K (A.x m) ∈ (⊥ : Submodule K _)
    rw [Submodule.mem_bot]
    rcases m with l | j
    · exact hu l
    · rw [derivation_dependent_coordinate _ A j]
      exact Finset.sum_eq_zero fun l _ => by rw [hu l, smul_zero]

private theorem field_criterion_of_generating_relations (A : EtaleCoordinateChart y n) (trace_bound_of_entry_bounds : HasTrdeg_1 k K n) :
    IsTranscendenceBasis k fun l => A.x (.inl l) := by
  classical
  set u : Fin n → K := fun l => A.x (.inl l)
  set L := IntermediateField.adjoin k (Set.range u)
  have hsub : Subsingleton Ω[K⁄L] := by
    have key : ∀ ω : Ω[K⁄L], ω = 0 := by
      intro ω
      have hω : ω ∈ Submodule.span K (Set.range (KaehlerDifferential.D L K)) := by
        rw [KaehlerDifferential.span_range_derivation]; trivial
      induction hω using Submodule.span_induction with
      | mem x hx => obtain ⟨w, rfl⟩ := hx; exact relative_differential_eq_zero A w
      | zero => rfl
      | add _ _ _ _ h1 h2 => rw [h1, h2, add_zero]
      | smul c _ _ h => rw [h, smul_zero]
    exact ⟨fun a b => by rw [key a, key b]⟩
  have : Algebra.FormallyUnramified L K := ⟨hsub⟩
  have hfg : (⊤ : IntermediateField L K).FG := by
    refine ⟨Finset.univ.image A.x, ?_⟩
    rw [eq_top_iff]
    intro w _
    refine mem_subfield_of_gen_eq_top A.top
      (IntermediateField.adjoin L (↑(Finset.univ.image A.x) : Set K)).toSubfield ?_ w
    rintro (i | m)
    · exact i.elim0
    · exact IntermediateField.subset_adjoin L _ (by simp)
  have : Algebra.EssFiniteType L K := IntermediateField.fg_top_iff.mp hfg
  have : Algebra.IsSeparable L K := Algebra.FormallyUnramified.isSeparable L K
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range u)) K :=
    Algebra.IsAlgebraic.trans (Algebra.adjoin k (Set.range u)) L K
  obtain ⟨s, hs⟩ := trace_bound_of_entry_bounds
  exact Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k u
    hs.cardinalMk_eq_trdeg.le

end Independent

section Presentation

variable (k : Type) [Field k]

private abbrev etale_polynomial_ring (n s : ℕ) : Type := MvPolynomial (Fin s ⊕ Unit) (MvPolynomial (Fin n) k)

private def polynomial_variables (n s : ℕ) : Fin 0 ⊕ Fin n ⊕ Fin s → etale_polynomial_ring k n s :=
  Sum.elim (fun i => i.elim0) (Sum.elim (fun l => C (X l)) (fun j => X (.inl j)))

private def polynomial_extension_hom (n s : ℕ) : MvPolynomial (Fin 0 ⊕ Fin n ⊕ Fin s) ℤ →ₐ[ℤ] etale_polynomial_ring k n s :=
  aeval (polynomial_variables k n s)

private def etale_chart_equations (A : EtaleCoordinateChart y n) : Fin A.s ⊕ Unit → etale_polynomial_ring k n A.s :=
  Sum.elim (fun i => polynomial_extension_hom k n A.s (A.ρ i))
    (fun _ => X (.inr ()) * polynomial_extension_hom k n A.s (etale_jacobian_matrix A).det - 1)

private abbrev etale_chart_index (A : EtaleCoordinateChart y n) : Type :=
  etale_polynomial_ring k n A.s ⧸ Ideal.span (Set.range (etale_chart_equations k A))

private theorem pderiv_coordinate_substitution {s : ℕ} (a : Fin s) (g : MvPolynomial (Fin 0 ⊕ Fin n ⊕ Fin s) ℤ) :
    pderiv (.inl a) (polynomial_extension_hom k n s g) = polynomial_extension_hom k n s (pderiv (.inr (.inr a)) g) := by
  classical
  induction g using MvPolynomial.induction_on with
  | C c => simp [polynomial_extension_hom]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m hp =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, hp, map_add]
    rw [show polynomial_extension_hom k n s (X m) = polynomial_variables k n s m from aeval_X _ _]
    rcases m with i | l | j
    · exact i.elim0
    · simp [polynomial_variables, pderiv_X]
    · simp [polynomial_variables, pderiv_X, Pi.single_apply]

private theorem pderiv_extra_variable_eq_zero {s : ℕ} (g : MvPolynomial (Fin 0 ⊕ Fin n ⊕ Fin s) ℤ) :
    pderiv (.inr ()) (polynomial_extension_hom k n s g) = 0 := by
  classical
  induction g using MvPolynomial.induction_on with
  | C c => simp [polynomial_extension_hom]
  | add p q hp hq => simp only [map_add, hp, hq, add_zero]
  | mul_X p m hp =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, hp, mul_zero, add_zero]
    rw [show polynomial_extension_hom k n s (X m) = polynomial_variables k n s m from aeval_X _ _]
    rcases m with i | l | j
    · exact i.elim0
    · simp [polynomial_variables]
    · simp [polynomial_variables, pderiv_X]

variable (A : EtaleCoordinateChart y n)

private def quotient_presubmersive_presentation : Algebra.PreSubmersivePresentation (MvPolynomial (Fin n) k) (etale_chart_index k A)
    (Fin A.s ⊕ Unit) (Fin A.s ⊕ Unit) :=
  Algebra.PreSubmersivePresentation.naive (v := etale_chart_equations k A) id Function.injective_id

private theorem jacobian_entry_eq_partial_derivative (i j : Fin A.s ⊕ Unit) :
    (quotient_presubmersive_presentation k A).jacobiMatrix i j = pderiv i (etale_chart_equations k A j) :=
  Algebra.PreSubmersivePresentation.jacobiMatrix_naive _ _ _ _ i j

private theorem jacobi_det_eq_lift_mul : (quotient_presubmersive_presentation k A).jacobiMatrix.det =
    polynomial_extension_hom k n A.s (etale_jacobian_matrix A).det * polynomial_extension_hom k n A.s (etale_jacobian_matrix A).det := by
  set M := (quotient_presubmersive_presentation k A).jacobiMatrix
  have h21 : M.toBlocks₂₁ = 0 := by
    refine Matrix.ext fun u b => ?_
    cases u
    simp [M, Matrix.toBlocks₂₁, jacobian_entry_eq_partial_derivative, etale_chart_equations, pderiv_extra_variable_eq_zero]
  rw [← Matrix.fromBlocks_toBlocks M, h21, Matrix.det_fromBlocks_zero₂₁]
  congr 1
  · have : M.toBlocks₁₁ = (polynomial_extension_hom k n A.s).toRingHom.mapMatrix (etale_jacobian_matrix A).transpose := by
      refine Matrix.ext fun a b => ?_
      simp [M, Matrix.toBlocks₁₁, jacobian_entry_eq_partial_derivative, etale_chart_equations, pderiv_coordinate_substitution, etale_jacobian_matrix]
    rw [this, ← RingHom.map_det, Matrix.det_transpose]
    rfl
  · rw [Matrix.det_unique]
    simp [M, Matrix.toBlocks₂₂, jacobian_entry_eq_partial_derivative, etale_chart_equations, pderiv_extra_variable_eq_zero, pderiv_X]

private theorem determinant_of_weighted_integral_realization : IsUnit (algebraMap (etale_polynomial_ring k n A.s) (etale_chart_index k A)
    (polynomial_extension_hom k n A.s (etale_jacobian_matrix A).det)) := by
  refine isUnit_iff_exists_inv.mpr
    ⟨algebraMap _ (etale_chart_index k A) (X (Sum.inr ()) : etale_polynomial_ring k n A.s), ?_⟩
  rw [← map_mul, mul_comm, ← map_one (algebraMap (etale_polynomial_ring k n A.s) (etale_chart_index k A)),
    Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq]
  exact Ideal.subset_span ⟨.inr (), rfl⟩

private def submersive_presentation : Algebra.SubmersivePresentation (MvPolynomial (Fin n) k) (etale_chart_index k A)
    (Fin A.s ⊕ Unit) (Fin A.s ⊕ Unit) where
  __ := quotient_presubmersive_presentation k A
  jacobian_isUnit := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, jacobi_det_eq_lift_mul, map_mul]
    exact (determinant_of_weighted_integral_realization k A).mul (determinant_of_weighted_integral_realization k A)

private theorem etale_coordinate_quotient : Algebra.Etale (MvPolynomial (Fin n) k) (etale_chart_index k A) := by
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 (MvPolynomial (Fin n) k)
      (etale_chart_index k A) :=
    (submersive_presentation k A).isStandardSmoothOfRelativeDimension (by simp [Algebra.Presentation.dimension])
  infer_instance

end Presentation

section Quotient

variable (k : Type) [Field k] [Algebra k K] (A : EtaleCoordinateChart y n)

private def presentation_eval_hom : etale_polynomial_ring k n A.s →+* K :=
  eval₂Hom (aeval fun l => A.x (.inl l) : MvPolynomial (Fin n) k →ₐ[k] K).toRingHom
    (Sum.elim (fun j => A.x (.inr j)) fun _ => aeval (Sum.elim y A.x) A.inv)

private theorem eval_chart_extension (g : MvPolynomial (Fin 0 ⊕ Fin n ⊕ Fin A.s) ℤ) :
    presentation_eval_hom k A (polynomial_extension_hom k n A.s g) = aeval (Sum.elim y A.x) g := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [polynomial_extension_hom]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m hp =>
    rw [map_mul, map_mul, hp, map_mul]
    congr 1
    rw [show polynomial_extension_hom k n A.s (X m) = polynomial_variables k n A.s m from aeval_X _ _]
    rcases m with i | l | j
    · exact i.elim0
    · simp [polynomial_variables, presentation_eval_hom]
    · simp [polynomial_variables, presentation_eval_hom]

private theorem span_relations_le_ker :
    Ideal.span (Set.range (etale_chart_equations k A)) ≤ RingHom.ker (presentation_eval_hom k A) := by
  rw [Ideal.span_le]
  rintro _ ⟨i | _, rfl⟩
  · simp [etale_chart_equations, eval_chart_extension, A.root i]
  · have h : aeval (Sum.elim y A.x) A.inv * aeval (Sum.elim y A.x) (etale_jacobian_matrix A).det = 1 := by
      rw [← map_mul]; exact A.unit
    simp only [SetLike.mem_coe, RingHom.mem_ker, etale_chart_equations, Sum.elim_inr, map_sub, map_mul, map_one,
      eval_chart_extension]
    rw [show presentation_eval_hom k A (X (Sum.inr ())) = aeval (Sum.elim y A.x) A.inv by simp [presentation_eval_hom], h,
      sub_self]

private def ideal_evaluation_hom : etale_chart_index k A →+* K :=
  Ideal.Quotient.lift _ (presentation_eval_hom k A) fun _ ha => RingHom.mem_ker.mp (span_relations_le_ker k A ha)

private theorem eval_algebra_map_eq_aeval (r : MvPolynomial (Fin n) k) :
    ideal_evaluation_hom k A (algebraMap _ (etale_chart_index k A) r) = aeval (fun l => A.x (.inl l)) r := by
  rw [IsScalarTower.algebraMap_apply _ (etale_polynomial_ring k n A.s) (etale_chart_index k A),
    Ideal.Quotient.algebraMap_eq, ideal_evaluation_hom, Ideal.Quotient.lift_mk]
  simp [presentation_eval_hom]

private theorem coordinate_image_mem_adjoin (c : etale_chart_index k A) :
    ideal_evaluation_hom k A c ∈ Algebra.adjoin k (Set.range A.x) := by
  set B := Algebra.adjoin k (Set.range A.x)
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective c
  rw [ideal_evaluation_hom, Ideal.Quotient.lift_mk]
  induction g using MvPolynomial.induction_on with
  | C r =>
    have hr : aeval (fun l => A.x (.inl l)) r ∈
        Algebra.adjoin k (Set.range fun l => A.x (.inl l)) := by
      rw [← MvPolynomial.aeval_range]; exact ⟨r, rfl⟩
    have hle : Algebra.adjoin k (Set.range fun l => A.x (.inl l)) ≤ B :=
      Algebra.adjoin_mono (by rintro _ ⟨l, rfl⟩; exact ⟨.inl l, rfl⟩)
    simpa [presentation_eval_hom] using hle hr
  | add p q hp hq => rw [map_add]; exact B.add_mem hp hq
  | mul_X p m hp =>
    rw [map_mul]
    refine B.mul_mem hp ?_
    rcases m with j | _
    · have h : A.x (.inr j) ∈ B := Algebra.subset_adjoin ⟨.inr j, rfl⟩
      simpa [presentation_eval_hom] using h
    · simp only [presentation_eval_hom, coe_eval₂Hom, eval₂_X, Sum.elim_inr]
      refine aeval_int_mem_valuation_subring_2 (B := B.toSubring) _ (fun m => ?_) _
      rcases m with i | m
      · exact i.elim0
      · exact Algebra.subset_adjoin ⟨m, rfl⟩

private def coordinate_adjoin_map : etale_chart_index k A →+* Algebra.adjoin k (Set.range A.x) :=
  (ideal_evaluation_hom k A).codRestrict _ (coordinate_image_mem_adjoin k A)

private theorem coordinate_adjoin_map_surjective : Function.Surjective (coordinate_adjoin_map k A) := by
  rintro ⟨b, hb⟩
  suffices ∃ c, ideal_evaluation_hom k A c = b by
    obtain ⟨c, hc⟩ := this
    exact ⟨c, Subtype.ext hc⟩
  induction hb using Algebra.adjoin_induction with
  | mem w hw =>
    obtain ⟨m, rfl⟩ := hw
    rcases m with l | j
    · exact ⟨algebraMap (MvPolynomial (Fin n) k) (etale_chart_index k A) (X l), by
        rw [eval_algebra_map_eq_aeval, aeval_X]⟩
    · refine ⟨Ideal.Quotient.mk _ (X (.inl j)), ?_⟩
      simp [ideal_evaluation_hom, presentation_eval_hom]
  | algebraMap r =>
    exact ⟨algebraMap (MvPolynomial (Fin n) k) (etale_chart_index k A) (C r), by
      rw [eval_algebra_map_eq_aeval, aeval_C]⟩
  | add a b _ _ ha hb =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨d, hd⟩ := hb
    exact ⟨c + d, by rw [map_add, hc, hd]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨d, hd⟩ := hb
    exact ⟨c * d, by rw [map_mul, hc, hd]⟩

private theorem ker_under_eq_bot (trace_bound_of_entry_bounds : HasTrdeg_1 k K n) :
    (RingHom.ker (coordinate_adjoin_map k A)).under (MvPolynomial (Fin n) k) = ⊥ := by
  rw [eq_bot_iff]
  intro r hr
  rw [Ideal.mem_bot]
  have h1 : coordinate_adjoin_map k A (algebraMap _ _ r) = 0 := hr
  have h2 : aeval (fun l => A.x (.inl l)) r = 0 := by
    rw [← eval_algebra_map_eq_aeval]
    exact congrArg Subtype.val h1
  exact (field_criterion_of_generating_relations A trace_bound_of_entry_bounds).1 (h2.trans (map_zero _).symm)

theorem regular_local_ring_coordinate_algebra (trace_bound_of_entry_bounds : HasTrdeg_1 k K n)
    (q : PrimeSpectrum (Algebra.adjoin k (Set.range A.x))) :
    IsRegularLocalRing (Localization.AtPrime q.asIdeal) := by
  set R := MvPolynomial (Fin n) k
  set φ := coordinate_adjoin_map k A
  have := etale_coordinate_quotient k A
  set q' := q.asIdeal.comap φ
  have : q'.IsPrime := Ideal.comap_isPrime _ _
  set D := Localization.AtPrime q'
  have : IsRegularLocalRing D := regular_local_ring_of_etale R _ q'
  have : IsDomain D := w_arith.AnalyticHypotheses.domain_localization_of_etale (P := R) q'
  have : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  have : (RingHom.ker (algebraMap (etale_chart_index k A) D)).IsPrime := RingHom.ker_isPrime _
  have hle : RingHom.ker (algebraMap (etale_chart_index k A) D) ≤ RingHom.ker φ := by
    intro c hc
    obtain ⟨⟨t, ht⟩, htc⟩ := (IsLocalization.map_eq_zero_iff q'.primeCompl D c).mp hc
    have h1 : φ t * φ c = 0 := by rw [← map_mul, htc, map_zero]
    have exc_101 : φ t ≠ 0 := fun h => ht (by
      change φ t ∈ q.asIdeal
      rw [h]
      exact q.asIdeal.zero_mem)
    exact (mul_eq_zero.mp h1).resolve_left exc_101
  have h_loc_14332 : (RingHom.ker (algebraMap (etale_chart_index k A) D)).under R =
      (RingHom.ker φ).under R := by
    rw [ker_under_eq_bot k A trace_bound_of_entry_bounds]
    exact le_bot_iff.mp ((Ideal.comap_mono hle).trans (ker_under_eq_bot k A trace_bound_of_entry_bounds).le)
  have exists_det_difference_representation := Algebra.QuasiFinite.eq_of_le_of_under_eq (R := R) _ _ hle h_loc_14332
  let e := RingHom.quotientKerEquivOfSurjective (coordinate_adjoin_map_surjective k A)
  let symmetric_shear_conjugation : etale_chart_index k A ⧸ RingHom.ker φ →+* D :=
    Ideal.Quotient.lift _ (algebraMap (etale_chart_index k A) D) fun c hc => by
      rw [← exists_det_difference_representation] at hc
      exact hc
  let g : Algebra.adjoin k (Set.range A.x) →+* D := symmetric_shear_conjugation.comp e.symm.toRingHom
  have hg : ∀ c, g (φ c) = algebraMap (etale_chart_index k A) D c := by
    intro c
    have : e.symm (φ c) = Ideal.Quotient.mk _ c := by
      rw [RingEquiv.symm_apply_eq]
      rfl
    change symmetric_shear_conjugation (e.symm (φ c)) = _
    rw [this]
    rfl
  let : Algebra (Algebra.adjoin k (Set.range A.x)) D := g.toAlgebra
  have hloc : IsLocalization q.asIdeal.primeCompl D := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨b, hb⟩
      obtain ⟨c, rfl⟩ := coordinate_adjoin_map_surjective k A b
      change IsUnit (g (φ c))
      rw [hg]
      exact IsLocalization.map_units D (⟨c, hb⟩ : q'.primeCompl)
    · intro d
      obtain ⟨⟨c, t⟩, hd⟩ := IsLocalization.surj q'.primeCompl d
      refine ⟨⟨φ c, ⟨φ t, t.2⟩⟩, ?_⟩
      change d * g (φ t) = g (φ c)
      rw [hg, hg]
      exact hd
    · intro evr_100 blm_100 h
      obtain ⟨c1, rfl⟩ := coordinate_adjoin_map_surjective k A evr_100
      obtain ⟨c2, rfl⟩ := coordinate_adjoin_map_surjective k A blm_100
      change g (φ c1) = g (φ c2) at h
      rw [hg, hg] at h
      obtain ⟨⟨t, ht⟩, htc⟩ := IsLocalization.exists_of_eq (M := q'.primeCompl) h
      exact ⟨⟨φ t, ht⟩, by simpa using congrArg φ htc⟩
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv q.asIdeal.primeCompl D (Localization.AtPrime q.asIdeal)).toRingEquiv

end Quotient

end EtaleCoordinateChart

end w_arith.V.SchemeSetting_1

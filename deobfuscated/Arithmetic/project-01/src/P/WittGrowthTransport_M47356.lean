module
public import P.JacobianSystem_M69832
public import P.SmoothHomogeneousFamily_M54617
public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Mathlib.RingTheory.MvPolynomial.Localization

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.PolynomialRelations_11

open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.number_field_absolute_value_condition_33 w_arith.number_field_valuation_condition_1 w_arith.AnalyticHypotheses w_arith.AbelianHeights_1 Fintype TensorProduct
open scoped Nat

variable {g M : ℕ}

section Transport

variable {C R R' N N' : Type*} [LinearOrder C] [CommRing R] [CommRing R'] [AddCommGroup N] [Module R N]
  [AddCommGroup N'] [Module R' N'] (e : N ≃+ N') {y : C → Module.End R N} {y' : C → Module.End R' N'}

private lemma map_endomorphism_pow {f : Module.End R N} {f' : Module.End R' N'}
    (h : ∀ z, e (f z) = f' (e z)) (n : ℕ) (z : N) : e ((f ^ n) z) = (f' ^ n) (e z) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Module.End.mul_apply, h, ih, pow_succ', Module.End.mul_apply]

private lemma map_finset_endomorphism_1 (h : ∀ c z, e (y c z) = y' c (e z)) (I : Finset C) (z : N) :
    e (curve_open_pair_data.finset_endomorphism y I z) = curve_open_pair_data.finset_endomorphism y' I (e z) := by
  have key : ∀ l : List C, e ((l.map y).prod z) = (l.map y').prod (e z) := by
    intro l
    induction l generalizing z with
    | nil => simp
    | cons c l ih => simp [Module.End.mul_apply, h, ih]
  exact key _

private lemma map_finset_operator_sum (h : ∀ c z, e (y c z) = y' c (e z)) (n : ℕ) (b : Finset C → N)
    (J : Finset C) : e (curve_open_pair_data.finset_operator_sum y n b J) = curve_open_pair_data.finset_operator_sum y' n (fun I => e (b I)) J := by
  simp [curve_open_pair_data.finset_operator_sum, map_endomorphism_pow e (h _)]

private theorem witt_growth_transport {ℳ : ℕ → Submodule R N} {ℳ' : ℕ → Submodule R' N'}
    (hy : ∀ c z, e (y c z) = y' c (e z)) (h_arg_5170 : ∀ d z, z ∈ ℳ d ↔ e z ∈ ℳ' d) {q m : ℕ}
    (h : curve_open_pair_data.witt_growth_condition y' ℳ' q m) : curve_open_pair_data.witt_growth_condition y ℳ q m := by
  intro n c hc hcyc
  obtain ⟨n', b, hb, hcb⟩ := h n (fun I => e (c I)) (fun I hI => (h_arg_5170 _ _).1 (hc I hI)) fun J blo_104 => by
    obtain ⟨k, hk⟩ := hcyc J blo_104
    refine ⟨k, ?_⟩
    have := congrArg e hk
    rwa [map_endomorphism_pow e (map_finset_endomorphism_1 e hy J), map_finset_operator_sum e hy, map_zero] at this
  refine ⟨n', fun I => e.symm (b I), fun I hI => (h_arg_5170 _ _).2 (by simpa using hb I hI), fun I hI => ?_⟩
  apply e.injective
  rw [map_endomorphism_pow e (map_finset_endomorphism_1 e hy I), map_finset_operator_sum e hy, hcb I hI]
  simp

end Transport

section BaseChange

universe u

variable {ι B B' ν : Type u} [CommRing B] [CommRing B'] [Algebra B B'] [DecidableEq ν]
  (𝔞 : Ideal (MvPolynomial ι B))

private def quotient_base_change_equiv :
    (MvPolynomial ι B ⧸ 𝔞) ⊗[B] B' ≃+*
      MvPolynomial ι B' ⧸ 𝔞.map (MvPolynomial.map (algebraMap B B')) :=
  (Algebra.TensorProduct.quotientTensorEquiv (R := B) B B' _ 𝔞).toRingEquiv.trans <|
    Ideal.quotientEquiv _ _
      ((Algebra.TensorProduct.comm B _ B').toRingEquiv.trans
        (algebraTensorAlgEquiv B B').toRingEquiv) <| by
      rw [Ideal.map_map]
      congr 1
      ext p <;> simp

private lemma quotient_tensor_map (p : MvPolynomial ι B) (b : B') :
    quotient_base_change_equiv 𝔞 (Ideal.Quotient.mk 𝔞 p ⊗ₜ b) =
      Ideal.Quotient.mk _ (b • MvPolynomial.map (algebraMap B B') p) := by
  simp [quotient_base_change_equiv]

private def quotient_tensor_finsupp_equiv :
    (MvPolynomial ι B ⧸ 𝔞) ⊗[B] (ν →₀ B') ≃+
      (ν →₀ MvPolynomial ι B' ⧸ 𝔞.map (MvPolynomial.map (algebraMap B B'))) :=
  (finsuppRight B B (MvPolynomial ι B ⧸ 𝔞) B' ν).toAddEquiv.trans
    (Finsupp.mapRange.addEquiv (quotient_base_change_equiv 𝔞).toAddEquiv)

private lemma quotient_base_change_pure_tensor (p : MvPolynomial ι B) (f : ν →₀ B') (i : ν) :
    quotient_tensor_finsupp_equiv 𝔞 (Ideal.Quotient.mk 𝔞 p ⊗ₜ f) i =
      Ideal.Quotient.mk _ (f i • MvPolynomial.map (algebraMap B B') p) := by
  simp [quotient_tensor_finsupp_equiv, quotient_tensor_map]

private lemma quotient_tensor_variable_action (c : ι) (z) (i : ν) :
    quotient_tensor_finsupp_equiv 𝔞 (curve_open_pair_data.tensor_mul_var 𝔞 (ν →₀ B') c z) i =
      Ideal.Quotient.mk _ (X c) * quotient_tensor_finsupp_equiv 𝔞 z i := by
  induction z using TensorProduct.inductionOn with
  | tmul u f =>
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective u
    simp only [curve_open_pair_data.tensor_mul_var, LinearMap.rTensor_tmul, LinearMap.mulLeft_apply, ← map_mul,
      quotient_base_change_pure_tensor]
    rw [map_mul, map_X, mul_smul_comm]
  | add z w hz hw => simp_all [mul_add]

private lemma mem_tensor_filtration_iff (d : ℕ) (z) :
    z ∈ curve_open_pair_data.tensor_degree_filtration 𝔞 (ν →₀ B') d ↔ ∀ i, quotient_tensor_finsupp_equiv 𝔞 z i ∈ LinearMap.range
      ((Ideal.Quotient.mkₐ B' (𝔞.map (MvPolynomial.map (algebraMap B B')))).toLinearMap ∘ₗ
        (homogeneousSubmodule ι B' d).subtype) := by
  constructor
  · rintro ⟨t, rfl⟩ i
    induction t using TensorProduct.inductionOn with
    | tmul s f =>
      have hs := ((mem_homogeneousSubmodule _ _).1 s.2).map (algebraMap B B')
      refine ⟨⟨f i • MvPolynomial.map (algebraMap B B') s,
        Submodule.smul_mem _ _ ((mem_homogeneousSubmodule _ _).2 hs)⟩, ?_⟩
      simp [quotient_base_change_pure_tensor]
    | add t t' ht ht' => simpa using add_mem ht ht'
  · intro h
    have hmono : ∀ i (μ : ι →₀ ℕ) (b : B'), μ.degree = d →
        (quotient_tensor_finsupp_equiv 𝔞).symm (Finsupp.single i
          (Ideal.Quotient.mk (𝔞.map (MvPolynomial.map (algebraMap B B'))) (monomial μ b))) ∈
          curve_open_pair_data.tensor_degree_filtration 𝔞 (ν →₀ B') d := by
      intro i μ b hμ
      have : (quotient_tensor_finsupp_equiv 𝔞).symm (Finsupp.single i
          (Ideal.Quotient.mk (𝔞.map (MvPolynomial.map (algebraMap B B'))) (monomial μ b))) =
          Ideal.Quotient.mk 𝔞 (monomial μ 1) ⊗ₜ Finsupp.single i b := by
        rw [AddEquiv.symm_apply_eq]
        ext j
        by_cases hj : i = j <;>
          simp [quotient_base_change_pure_tensor, hj, smul_monomial]
      rw [this]
      exact ⟨⟨monomial μ 1, (mem_homogeneousSubmodule _ _).2 (isHomogeneous_monomial _ hμ)⟩ ⊗ₜ
        Finsupp.single i b, by simp⟩
    rw [← (quotient_tensor_finsupp_equiv 𝔞).symm_apply_apply z, ← (quotient_tensor_finsupp_equiv 𝔞 z).sum_single,
      Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨⟨s, hs⟩, lie_weight_generator⟩ := h i
    rw [← lie_weight_generator, LinearMap.comp_apply, Submodule.subtype_apply, Submodule.coe_mk,
      AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, s.as_sum, map_sum,
      Finsupp.single_finsetSum, map_sum]
    refine Submodule.sum_mem _ fun μ hμ => hmono i μ _ ?_
    rw [Finsupp.degree_eq_weight_one]
    exact (mem_homogeneousSubmodule _ _).1 hs (mem_support_iff.mp hμ)

omit [Algebra B B'] [DecidableEq ν] in
private lemma homogeneous_kernel_membership {J J' : Ideal (MvPolynomial ι B')} (h : J = J') (d : ℕ)
    (w : MvPolynomial ι B' ⧸ J) :
    Ideal.quotEquivOfEq h w ∈ LinearMap.range
      ((Ideal.Quotient.mkₐ B' J').toLinearMap ∘ₗ (homogeneousSubmodule ι B' d).subtype) ↔
    w ∈ LinearMap.range ((Ideal.Quotient.mkₐ B' J).toLinearMap ∘ₗ (homogeneousSubmodule ι B' d).subtype) := by
  subst h
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective w
  rfl

end BaseChange

section Relations

attribute [local instance] algebraMvPolynomial

variable {B K ι B' : Type} [CommRing B] [Field K] [CharZero K] [Algebra B K] [FaithfulSMul B K]
  (y : ι → K) [CommRing B'] [Algebra (index_lattice B K) B']

private lemma homogeneous_base_change :
    letI : Algebra B B' := ((algebraMap (index_lattice B K) B').comp
      (algebraMap B (index_lattice B K))).toAlgebra
    (RingHom.ker (aeval (R := index_lattice B K) y)).map
        (MvPolynomial.map (algebraMap (index_lattice B K) B')) =
      (RingHom.ker (aeval (R := B) y)).map (MvPolynomial.map (algebraMap B B')) := by
  let _ : Algebra B B' := ((algebraMap (index_lattice B K) B').comp
    (algebraMap B (index_lattice B K))).toAlgebra
  have is_unit_of_matrix_base_change : ∀ p : MvPolynomial ι B, MvPolynomial.map (algebraMap B B') p =
      MvPolynomial.map (algebraMap (index_lattice B K) B')
        (MvPolynomial.map (algebraMap B (index_lattice B K)) p) := fun p => by
    rw [MvPolynomial.map_map]
    rfl
  have h_loc_21108 : ∀ p : MvPolynomial ι B,
      aeval y (MvPolynomial.map (algebraMap B (index_lattice B K)) p) = aeval y p :=
    fun p => aeval_map_algebraMap _ _ _
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro p hp
    rw [Ideal.mem_comap]
    obtain ⟨⟨p₀, ⟨_, n, hn, rfl⟩⟩, hp₀⟩ := IsLocalization.surj
      ((Algebra.algebraMapSubmonoid B (nonZeroDivisors ℤ)).map (C (σ := ι))) p
    simp only [algebraMap_def, map_C] at hp₀
    have hu : IsUnit (algebraMap (index_lattice B K) B' (algebraMap B (index_lattice B K) n)) :=
      (IsLocalization.map_units (index_lattice B K) ⟨n, hn⟩).map _
    have h_mem_2046 : p₀ ∈ RingHom.ker (aeval (R := B) y) := by
      rw [RingHom.mem_ker, ← h_loc_21108, ← hp₀, map_mul, (RingHom.mem_ker).1 hp, zero_mul]
    have := Ideal.mem_map_of_mem (MvPolynomial.map (algebraMap B B')) h_mem_2046
    rw [is_unit_of_matrix_base_change, ← hp₀, map_mul, map_C] at this
    exact (Ideal.mul_unit_mem_iff_mem _ (hu.map C)).1 this
  · rw [Ideal.map_le_iff_le_comap]
    intro p hp
    rw [Ideal.mem_comap, is_unit_of_matrix_base_change]
    refine Ideal.mem_map_of_mem _ ?_
    rw [RingHom.mem_ker, h_loc_21108]
    exact hp

end Relations

theorem tensor_variable_growth {B K ι : Type} [CommRing B] [Field K] [CharZero K] [Algebra B K]
    [FaithfulSMul B K] [LinearOrder ι] (y : ι → K) {q m : ℕ}
    (h : ∀ (B' : Type) [CommRing B'] [Algebra B B'], curve_open_pair_data.witt_growth_condition
      (curve_open_pair_data.tensor_mul_var (RingHom.ker (aeval (R := B) y)) (Unit →₀ B'))
      (curve_open_pair_data.tensor_degree_filtration (RingHom.ker (aeval (R := B) y)) (Unit →₀ B')) q m)
    (B' : Type) [CommRing B'] [Algebra (index_lattice B K) B'] : curve_open_pair_data.witt_growth_condition
      (curve_open_pair_data.tensor_mul_var (RingHom.ker (aeval (R := index_lattice B K) y)) (Unit →₀ B'))
      (curve_open_pair_data.tensor_degree_filtration (RingHom.ker (aeval (R := index_lattice B K) y)) (Unit →₀ B')) q m := by
  let _ : Algebra B B' := ((algebraMap (index_lattice B K) B').comp
    (algebraMap B (index_lattice B K))).toAlgebra
  have hI := homogeneous_base_change (B := B) (K := K) (B' := B') y
  let e := (quotient_tensor_finsupp_equiv (ν := Unit) (B' := B') (RingHom.ker (aeval (R := index_lattice B K) y))).trans
    ((Finsupp.mapRange.addEquiv (Ideal.quotEquivOfEq hI).toAddEquiv).trans
      (quotient_tensor_finsupp_equiv (ν := Unit) (B' := B') (RingHom.ker (aeval (R := B) y))).symm)
  have he : ∀ z i, quotient_tensor_finsupp_equiv (RingHom.ker (aeval (R := B) y)) (e z) i =
      Ideal.quotEquivOfEq hI (quotient_tensor_finsupp_equiv (RingHom.ker (aeval (R := index_lattice B K) y)) z i) :=
    fun z i => by simp [e]
  refine witt_growth_transport e (fun c z => ?_) (fun d z => ?_) (h B')
  · apply (quotient_tensor_finsupp_equiv (ν := Unit) (B' := B') (RingHom.ker (aeval (R := B) y))).injective
    refine Finsupp.ext fun i => ?_
    rw [quotient_tensor_variable_action, he, he, quotient_tensor_variable_action, map_mul,
      Ideal.quotEquivOfEq_mk]
  · rw [mem_tensor_filtration_iff, mem_tensor_filtration_iff]
    simp only [he, homogeneous_kernel_membership]

end w_arith.AbelianHeights_1.PolynomialRelations_11

module

public import P.PairedIntegralsEqDiagonal_M44720

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.FiniteProbabilityActions
open MetricCone Had_100
variable {K : Type} [Field K] {G : Type} [Group G]
variable {I : Type} {𝒰 : Ultrafilter I}

theorem transport_mem_compact_chart {N : I → Fin_101.{0} K} {Ω : Fin_101.{0} K} (U : SubobjectUltraproduct 𝒰 N Ω) (h : ∀ i, (N i).paired_integrals_eq_diagonal = 1) {ι : Type} [Fintype ι]
    {S T : ∀ i, (N i).Sub ι} (e : ∀ᶠ i in (𝒰 : Filter I), S i = T i) : U.cls ι S = U.cls ι T := by
  obtain ⟨V, cls, -⟩ := U.exists_ultraproduct_quotient_realization h
  rw [← cls, ← cls]
  exact V.cls_eq_of_eventually_eq e

structure ProbabilityActionUltraproduct (𝒰 : Ultrafilter I) (O : I → ProbabilityAction K G) (P : ProbabilityAction K G) extends SubobjectUltraproduct 𝒰 (fun i => (O i).M) P.M where
  act : ∀ g ι [Fintype ι] A, (P.a.hom g).app ι (cls ι A) = cls ι fun i => ((O i).a.hom g).app ι (A i)

theorem exists_probability_action_ultraproduct (𝒰 : Ultrafilter I) (O : I → ProbabilityAction K G) : ∃ P, Nonempty (ProbabilityActionUltraproduct 𝒰 O P) := by
  have one : ∀ i, (O i).M.paired_integrals_eq_diagonal = 1 := fun i => (O i).one
  obtain ⟨Ω, ⟨U⟩⟩ := exists_subobject_ultraproduct 𝒰 (fun i => (O i).M) one
  obtain ⟨a, ha⟩ := U.base_preserving_action_on_lattice one (fun _ => ⊤) (fun _ => .of_forall fun _ => trivial)
    fun i => (O i).a.comp (Subgroup.subtype ⊤)
  exact ⟨⟨Ω, a, U.paired_integrals_eq_diagonal one⟩, ⟨⟨U, fun g ι _ A => (ha g ι A _ (.of_forall fun _ => ⟨trivial, rfl⟩)).symm⟩⟩⟩

theorem formally_etale_derivation_extension {α : I → Type*} [∀ i, Nonempty (α i)] (s : Set I) (f : ∀ i ∈ s, α i) :
    ∃ F : ∀ i, α i, ∀ i (hi : i ∈ s), F i = f i hi := by
  classical exact ⟨fun i => if hi : i ∈ s then f i hi else Classical.arbitrary _, fun i hi => dite_eq_left hi⟩

namespace ProbabilityActionUltraproduct
variable {O : I → ProbabilityAction K G} {P : ProbabilityAction K G} (U : ProbabilityActionUltraproduct 𝒰 O P)

theorem cls_eq_of_eventually_eq {ι : Type} [Fintype ι] {S T : ∀ i, (O i).M.Sub ι} (e : ∀ᶠ i in (𝒰 : Filter I), S i = T i) :
    U.cls ι S = U.cls ι T := transport_mem_compact_chart U.toSubobjectUltraproduct (fun i => (O i).one) e

theorem ultralimit_map_equivariant {Q : ProbabilityAction K G} {s : Set I} {ι : Type} [Fintype ι]
    (f : ∀ i ∈ s, Q.M.Sub ι → (O i).M.Sub ι) (Φ : Q.M.Sub ι → P.M.Sub ι)
    (hΦ : ∀ A (T : ∀ i, (O i).M.Sub ι), (∀ i (hi : i ∈ s), T i = f i hi A) → Φ A = U.cls ι T) (g : G)
    (hf : ∀ i hi A, f i hi ((Q.a.hom g).app ι A) = ((O i).a.hom g).app ι (f i hi A)) (A : Q.M.Sub ι) :
    Φ ((Q.a.hom g).app ι A) = (P.a.hom g).app ι (Φ A) := by
  obtain ⟨T, hT⟩ := formally_etale_derivation_extension (α := fun i => (O i).M.Sub ι) s fun i hi => f i hi A
  rw [hΦ A T hT, U.act]
  exact hΦ _ _ fun i hi => by rw [hT i hi, hf]

theorem ultrafilter_limit_of_bounded_family {Q : ProbabilityAction K G} {s : Set I} (hs : s ∈ 𝒰) (d : ∀ i ∈ s, EquivariantSubobjectMap Q.a (O i).a) :
    ∃ D : EquivariantSubobjectMap Q.a P.a, ∀ (x : Q.M.F) (y : ∀ i, (O i).M.F), (∀ i (hi : i ∈ s), y i = (d i hi).adjoint_sub_eq_smul_imaginary_unit x) →
      ultrafilter_bounded 𝒰 y ∧ D.adjoint_sub_eq_smul_imaginary_unit x = U.lim y := by
  obtain ⟨D, transfer_invariant_valuation_predicate, adjoint_sub_eq_smul_imaginary_unit⟩ := U.toSubobjectUltraproduct.exists_ultraproduct_submodule_map (fun i => (O i).one) s hs fun i hi => (d i hi).toMeasurePreservingSubmoduleMap
  exact ⟨⟨D, fun g ι _ => U.ultralimit_map_equivariant (fun i hi => (d i hi).transfer_invariant_valuation_predicate ι) (D.transfer_invariant_valuation_predicate ι) (transfer_invariant_valuation_predicate ι) g
    fun i hi => (d i hi).modular_action_equivariance g ι⟩, adjoint_sub_eq_smul_imaginary_unit⟩
end ProbabilityActionUltraproduct

theorem ultralimit_hom_of_eventually {M Ω : Fin_101.{0} K} {N : I → Fin_101.{0} K} (U : SubobjectUltraproduct 𝒰 N Ω) (h : ∀ i, (N i).paired_integrals_eq_diagonal = 1) {s : Set I}
    (hs : s ∈ 𝒰) (φ : ∀ i ∈ s, M.toint_102.Hom (N i).toint_102)
    (hφ : ∀ i hi ι [Fintype ι] (S : M.Sub ι), Fin_101.eta_100 (M := N i) ((φ i hi).app ι S) = Fin_101.eta_100 S) :
    ∃ (Φ : M.toint_102.Hom Ω.toint_102) (hΦ : ∀ ι [Fintype ι] (S : M.Sub ι), Fin_101.eta_100 (M := Ω) (Φ.app ι S) = Fin_101.eta_100 S),
      (∀ ι [Fintype ι] (S : M.Sub ι) (T : ∀ i, (N i).Sub ι), (∀ i (hi : i ∈ s), T i = (φ i hi).app ι S) →
        Φ.app ι S = U.cls ι T) ∧
      ∀ (x : M.F) (y : ∀ i, (N i).F), (∀ i (hi : i ∈ s), y i = Fin_101.map_mem_cone_of_maps_generators (φ i hi) (hφ i hi Unit) x) →
        ultrafilter_bounded 𝒰 y ∧ Fin_101.map_mem_cone_of_maps_generators Φ (hΦ Unit) x = U.lim y := by
  obtain ⟨Φ, hΦ⟩ := U.exists_group_hom_of_mul_on_points h s hs φ hφ
  refine ⟨Φ, fun ι _ S => (hΦ ι S).1, fun ι _ S => (hΦ ι S).2, fun x y e => ?_⟩
  have eq_zero_of_mem_kernel : ultrafilter_bounded 𝒰 y := Mri_100.ultrafilter_family_condition.ultrafilter_condition_of_eventually_eq (μ := x.exists_computable_theta_level) (mem_of_superset hs fun i hi => by
    rw [Set.mem_ofPred_eq, e i hi, Fin_101.map_preserves_theta_level])
  refine ⟨eq_zero_of_mem_kernel, Mri_100.ext (funext fun t => ?_)⟩
  rw [U.ultrafilter_step y eq_zero_of_mem_kernel, Mri_100.left]
  exact biInf_congr fun r _ => (hΦ Unit (x.step r)).2 _ fun i hi => by rw [e i hi]; rfl

theorem ProbabilityActionUltraproduct.exists_admissible_action_hom {O : I → ProbabilityAction K G} {P Q : ProbabilityAction K G} (U : ProbabilityActionUltraproduct 𝒰 O P) {s : Set I} (hs : s ∈ 𝒰)
    (j : ∀ i ∈ s, AdmissibleActionHom Q.a (O i).a) : ∃ J : AdmissibleActionHom Q.a P.a,
      (∀ ι [Fintype ι] (S : Q.M.Sub ι) (T : ∀ i, (O i).M.Sub ι), (∀ i (hi : i ∈ s), T i = (j i hi).hom.app ι S) →
        J.hom.app ι S = U.cls ι T) ∧
      ∀ (x : Q.M.F) (y : ∀ i, (O i).M.F), (∀ i (hi : i ∈ s), y i = (j i hi).adjoint_sub_eq_smul_imaginary_unit x) →
        ultrafilter_bounded 𝒰 y ∧ J.adjoint_sub_eq_smul_imaginary_unit x = U.lim y := by
  obtain ⟨Φ, eta_100, app, adjoint_sub_eq_smul_imaginary_unit⟩ := ultralimit_hom_of_eventually U.toSubobjectUltraproduct (fun i => (O i).one) hs (fun i hi => (j i hi).hom)
    fun i hi => (j i hi).eta_100
  exact ⟨⟨Φ, eta_100, fun g ι _ => U.ultralimit_map_equivariant (fun i hi => (j i hi).hom.app ι) (Φ.app ι) (app ι) g
    fun i hi => (j i hi).modular_action_equivariance g ι⟩, app, adjoint_sub_eq_smul_imaginary_unit⟩

theorem exists_coprime_polynomial_pair {O P : ProbabilityAction K G} (U : ProbabilityActionUltraproduct 𝒰 (fun _ => O) P) (c : I → G) (ρ : G →* G)
    (hc : ∀ g, ∀ᶠ n in (𝒰 : Filter I), c n * g * (c n)⁻¹ = ρ g) :
    ∃ j : AdmissibleActionHom O.a (P.a.comp ρ), ∀ x, ultrafilter_bounded 𝒰 (N := fun _ => O.M) (fun n => O.a.adjoint_sub_eq_smul_imaginary_unit (c n) x) ∧
      j.adjoint_sub_eq_smul_imaginary_unit x = U.lim fun n => O.a.adjoint_sub_eq_smul_imaginary_unit (c n) x := by
  obtain ⟨Φ, eta_100, app, adjoint_sub_eq_smul_imaginary_unit⟩ := ultralimit_hom_of_eventually U.toSubobjectUltraproduct (fun _ => O.one) univ_mem (fun n _ => O.a.hom (c n))
    fun n _ => O.a.eta_100 (c n)
  refine ⟨⟨Φ, eta_100, fun g ι _ A => ?_⟩, fun x => adjoint_sub_eq_smul_imaginary_unit x _ fun _ _ => rfl⟩
  rw [app ι _ _ fun _ _ => rfl, app ι A _ fun _ _ => rfl]
  refine (U.cls_eq_of_eventually_eq ?_).trans (U.act (ρ g) ι _).symm
  filter_upwards [hc g] with n hn
  rw [← O.a.mul, ← O.a.mul, ← hn, inv_mul_cancel_right]

end Ari_102.PrimeLocalAnalysis.FiniteProbabilityActions

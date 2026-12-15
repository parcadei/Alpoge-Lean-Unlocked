module

public import P.ArithmeticAction_M35644

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100

namespace Mri_100
variable {L L' : Type*} [CompleteValuedLattice L] [CompleteValuedLattice L'] (f : L →o L') (wed_100 : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)

def filtration_pair_condition (x y : Mri_100 L) : Prop := ∀ a b, val (f (x.step a) ⊓ f (y.step b)) = val (x.step a ⊓ y.step b)

variable {f}
theorem filtration_pair_condition.galois_family_estimate {x y : Mri_100 L} (h : filtration_pair_condition f x y) :
    dist (ultraproduct_order_hom_transfer f wed_100 ht x) (ultraproduct_order_hom_transfer f wed_100 ht y) = dist x y := by
  have h' : ∀ a b, val (f (y.step a) ⊓ f (x.step b)) = val (y.step a ⊓ x.step b) := fun a b => by
    rw [inf_comm, h b a, inf_comm]
  simp only [dist_eq_sqrt_integral, exists_monic_annihilator_of_commute, Con_101.rel, map_filtration_step, wed_100, h _ _, h']

theorem filtration_pair_condition.transfer_cone_add {x y : Mri_100 L} (h : filtration_pair_condition f x y) :
    ultraproduct_order_hom_transfer f wed_100 ht (x ⊞₂ y) = ultraproduct_order_hom_transfer f wed_100 ht x ⊞₂ ultraproduct_order_hom_transfer f wed_100 ht y :=
  ultraproduct_transfer_add f wed_100 ht (h.galois_family_estimate wed_100 ht)

include wed_100 ht in
theorem filtration_pair_condition.bilinear_rat_smul_left {x y : Mri_100 L} (h : filtration_pair_condition f x y) (t : ℝ≥0) : filtration_pair_condition f (t • x) y := fun a b => by
  rcases eq_or_ne t 0 with rfl | ne
  · rw [smul_eq_left_mul_matrix, weighted_scale_zero, const_step]
    split_ifs
    · rw [ht, top_inf_eq, top_inf_eq, wed_100]
    · rw [map_bot_eq_bot f wed_100, bot_inf_eq, bot_inf_eq, CompleteValuedLattice.val_bot, CompleteValuedLattice.val_bot]
  · rw [smul_step_bounds ne, h]
end Mri_100

namespace NormalizedMeasureAction
variable {K K' : Type} [Field K] [Field K'] (A : NormalizedMeasureAction K)

structure EquivariantRankPreservingMap (N : Fin_101.{0} K') (f : A.M.Sub Unit →o N.Sub Unit) (b : Fin_101.AdmissibleSubobjectAction (configuration_permutation_subgroup prime_measure_index) N) : Prop where
  eta_100 : ∀ S, Fin_101.eta_100 (f S) = Fin_101.eta_100 S
  top : f ⊤ = ⊤
  act : ∀ g S, (b.hom g).app Unit (f S) = f ((A.act.hom g).app Unit S)
  pair : ∀ x x' : configuration_space prime_measure_index, x.EventualResidueModel → x'.EventualResidueModel → Mri_100.filtration_pair_condition f (A.F x) (A.F x')
  power : ∀ {m} (c : DisjointPrimeBlocks m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K')
    (x : κ → Fin m → configuration_space prime_measure_index) (a : κ → ℝ), (∀ i j, (x i j).FiniteLeftContinuousFiltration (c.I j)) →
    Fin_101.eta_100 (M := N) (⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun r => v r i) (f ((A.F (c.pow (x i))).step (a i)))) =
      Fin_101.eta_100 (M := N) (⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun r => v r i)
        (f ((A.F (configuration_space.combine_configurations (List.ofFn (x i)))).step (a i))))

variable {A} {N : Fin_101.{0} K'} {f : A.M.Sub Unit →o N.Sub Unit} {b : Fin_101.AdmissibleSubobjectAction (configuration_permutation_subgroup prime_measure_index) N} (h : A.EquivariantRankPreservingMap N f b)

def EquivariantRankPreservingMap.lifted_constraint_subspace : NormalizedMeasureAction K' where
  M := N
  mass := by rw [Fin_101.paired_integrals_eq_diagonal, ← h.top, h.eta_100, ← A.mass, Fin_101.paired_integrals_eq_diagonal]
  F x := Mri_100.ultraproduct_order_hom_transfer f h.eta_100 h.top (A.F x)
  act := b.toAdmissibleSubobjectAction
  ratio_multiplier_eq := b.eta_100
  map_step_move g x a hx := (h.act g _).trans (congrArg f (A.map_step_move g x a hx))
  chain I x x' hx hx' hc p q r hp hq hr a a' :=
    (h.pair x x' hx hx' a a').trans (A.chain I x x' hx hx' hc p q r hp hq hr a a')
  normal x x' hx hx' :=
    let ⟨p, q, r, e⟩ := A.normal x x' hx hx'
    ⟨p, q, r, fun a a' => (h.pair x x' hx hx' a a').trans (e a a')⟩
  scale ξ x hξ hx := by rw [A.scale ξ x hξ hx, Mri_100.filtration_map_smul_1]
  add I I' x x' hx hx' hd := by rw [A.add I I' x x' hx hx' hd, (h.pair x x' ⟨I, hx⟩ ⟨I', hx'⟩).transfer_cone_add]
  lift ϱ I x hx := by
    rw [A.lift ϱ I x hx, ((h.pair _ x ⟨I, configuration_space.filtration_of_evaluation_condition le_rfl⟩ ⟨I, hx⟩).bilinear_rat_smul_left h.eta_100 h.top ϱ).transfer_cone_add,
      Mri_100.filtration_map_smul_1]
  dist_lift_eq ϱ I x x' hx hx' := by
    rw [(h.pair _ _ ⟨I, hx.lift ϱ.coe_nonneg⟩ ⟨I, hx'.lift ϱ.coe_nonneg⟩).galois_family_estimate h.eta_100 h.top,
      (h.pair x x' ⟨I, hx⟩ ⟨I, hx'⟩).galois_family_estimate h.eta_100 h.top,
      A.dist_lift_eq ϱ I x x' hx hx']
  power := h.power

end NormalizedMeasureAction

end Ari_102

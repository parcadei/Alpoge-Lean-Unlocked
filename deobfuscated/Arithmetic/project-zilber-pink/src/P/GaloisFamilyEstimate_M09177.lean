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
  have e : theta_add_two_smul (ultraproduct_order_hom_transfer f wed_100 ht x) (ultraproduct_order_hom_transfer f wed_100 ht y) = theta_add_two_smul x y :=
    joint_measure_eq_of_upper_rectangles _ _ fun a b => by
      rw [measure_upper_rectangle_eq_inf]
      exact (h a b).symm
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by rw [Mri_100.frame_dist_sq_eq_integral, Mri_100.frame_dist_sq_eq_integral, e])

theorem filtration_pair_condition.transfer_cone_add {x y : Mri_100 L} (h : filtration_pair_condition f x y) :
    ultraproduct_order_hom_transfer f wed_100 ht (x ⊞₂ y) = ultraproduct_order_hom_transfer f wed_100 ht x ⊞₂ ultraproduct_order_hom_transfer f wed_100 ht y :=
  ultraproduct_transfer_add f wed_100 ht (h.galois_family_estimate wed_100 ht)

include wed_100 ht in
theorem filtration_pair_condition.bilinear_rat_smul_left {x y : Mri_100 L} (h : filtration_pair_condition f x y) (t : ℝ≥0) : filtration_pair_condition f (t • x) y := by
  intro a b
  rcases eq_or_ne t 0 with rfl | t0
  · simp only [smul_eq_left_mul_matrix, unitriangular_reduction_step, ↓reduceIte, const_step]
    split_ifs
    · rw [ht, top_inf_eq, top_inf_eq, wed_100]
    · rw [map_bot_eq_bot f wed_100, bot_inf_eq, bot_inf_eq, CompleteValuedLattice.val_bot, CompleteValuedLattice.val_bot]
  · rw [smul_step_bounds t0]
    exact h _ b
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
  mass := by
    show Fin_101.eta_100 (⊤ : N.Sub Unit) = 1
    rw [← h.top, h.eta_100]
    exact A.mass
  F x := Mri_100.ultraproduct_order_hom_transfer f h.eta_100 h.top (A.F x)
  act := b.toAdmissibleSubobjectAction
  ratio_multiplier_eq := b.eta_100
  map_step_move g x a hx := (h.act g _).trans (congrArg f (A.map_step_move g x a hx))
  chain I x x' hx hx' hc p q r hp hq hr a a' :=
    (h.pair x x' hx hx' a a').trans (A.chain I x x' hx hx' hc p q r hp hq hr a a')
  normal x x' hx hx' :=
    let ⟨p, q, r, e⟩ := A.normal x x' hx hx'
    ⟨p, q, r, fun a b => (h.pair x x' hx hx' a b).trans (e a b)⟩
  scale ξ x hξ hx := by rw [A.scale ξ x hξ hx, Mri_100.filtration_map_smul_1]
  add I I' x x' hx hx' hd := by
    rw [A.add I I' x x' hx hx' hd]
    exact (h.pair x x' ⟨I, hx⟩ ⟨I', hx'⟩).transfer_cone_add h.eta_100 h.top
  lift ϱ I x hx := by
    have k := (h.pair _ x ⟨I, configuration_space.filtration_of_evaluation_condition le_rfl⟩ ⟨I, hx⟩).bilinear_rat_smul_left h.eta_100 h.top ϱ
    rw [A.lift ϱ I x hx, k.transfer_cone_add h.eta_100 h.top, Mri_100.filtration_map_smul_1]
  dist_lift_eq ϱ I x x' hx hx' :=
    ((h.pair _ _ ⟨I, hx.lift ϱ.2⟩ ⟨I, hx'.lift ϱ.2⟩).galois_family_estimate h.eta_100 h.top).trans
      ((A.dist_lift_eq ϱ I x x' hx hx').trans ((h.pair x x' ⟨I, hx⟩ ⟨I, hx'⟩).galois_family_estimate h.eta_100 h.top).symm)
  power := h.power

end NormalizedMeasureAction

end Ari_102

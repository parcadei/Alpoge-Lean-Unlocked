import P.SuccAboveApproximation_M94997

set_option autoImplicit false
noncomputable section
namespace PolynomialMatrix_4.P
open SiegelGeometry Matrix Complex
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule right_index_finset sym scalar_tower_polynomial_comparison weight_submonoid)
variable {g M : ℕ} {w w' : invariant_forms_submodule g → ℝ} {f f' : invariant_forms_submodule g → ℂ} {n n' a b c : ℤ} {F F' : invariant_forms_submodule g → WittCoordinateLift g} {v : invariant_forms_submodule g}

namespace double_block_equiv

def InvolutionPreservingRepresentation (n a b : ℤ) (F : invariant_forms_submodule g → WittCoordinateLift g) : Prop :=
  ∀ i j, IsTerm (fun v => (o153732 g : ℝ) ^ n * ((analytic_jet_coordinates v i i ^ 2) ^ a * (analytic_jet_coordinates v j j ^ 2) ^ b)) fun v => F v i j

theorem InvolutionPreservingRepresentation.T (h : InvolutionPreservingRepresentation n a b F) : InvolutionPreservingRepresentation n b a fun v => (F v)ᵀ := fun i j => by
  simpa only [transpose_apply, mul_comm (_ ^ a)] using h j i

variable (tm : TM)
include tm

theorem mono (h : IsTerm w f) (l : ∀ v ∈ ReductionCompatible g, w v ≤ w' v) : IsTerm w' f := ((tm g w w' f f).2.2.1 h).1 l
theorem congr (h : IsTerm w f) (e : ∀ v ∈ ReductionCompatible g, f v = f' v) : IsTerm w f' := ((tm g w w f f').2.2.1 h).2.1 e
theorem add (h : IsTerm w f) (h' : IsTerm w' f') : IsTerm (fun v => w v + w' v) fun v => f v + f' v :=
  (((tm g w w' f f').2.2.1 h).2.2.1 h').1
theorem mul (h : IsTerm w f) (h' : IsTerm w' f') : IsTerm (fun v => 2 * (w v * w' v)) fun v => f v * f' v :=
  (((tm g w w' f f').2.2.1 h).2.2.1 h').2
theorem const (z : ℂ) : IsTerm (fun _ : invariant_forms_submodule g => ‖z‖) fun _ => z := (tm g 0 0 0 0).1 z
omit tm in
theorem exi_106 (h : IsTerm w f) : IsTerm w fun v => -f v := fun v wed_100 =>
  ⟨(h v wed_100).1.neg, (norm_neg _).trans_le (h v wed_100).2.1, fun Δ => by simpa [fderiv_fun_neg] using (h v wed_100).2.2 Δ⟩
theorem pol_100 {ι : Type} (s : Finset ι) {G : ι → invariant_forms_submodule g → ℂ} (h : ∀ i, IsTerm w (G i)) :
    IsTerm (fun v => s.card * w v) fun v => ∑ i ∈ s, G i v := by
  induction s using Finset.cons_induction_on with
  | empty => simpa using const (g := g) tm 0
  | cons i s hi ih => exact congr tm (mono tm (add tm (h i) ih) fun v _ => by
      rw [Finset.card_cons]; push_cast; linarith) fun v _ => by rw [Finset.sum_cons]

theorem InvolutionPreservingRepresentation.con_101 {κ : ℝ} (hκ : κ ≤ o153732 g) (h : ∀ i j, IsTerm (fun v => κ * ((o153732 g : ℝ) ^ n * ((analytic_jet_coordinates v i i ^ 2) ^ a *
    (analytic_jet_coordinates v j j ^ 2) ^ b))) fun v => F v i j) (l : n + 1 ≤ n' := by norm_num) : InvolutionPreservingRepresentation n' a b F := fun i j =>
  mono tm (h i j) fun v _ => by
    have := (analytic_constant_lower_bounds g).2
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (zpow_le_zpow_right₀ (by linarith) l)) (by positivity)
    rw [zpow_add_one₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_left hκ (by positivity)
theorem InvolutionPreservingRepresentation.le (h : InvolutionPreservingRepresentation n a b F) (l : n + 1 ≤ n' := by norm_num) : InvolutionPreservingRepresentation n' a b F :=
  .con_101 tm (κ := 1) (by linarith [(analytic_constant_lower_bounds g).2]) (fun i j => by simpa only [one_mul] using h i j) l
theorem InvolutionPreservingRepresentation.add (h : InvolutionPreservingRepresentation n a b F) (h' : InvolutionPreservingRepresentation n a b F') (l : n + 1 ≤ n' := by norm_num) : InvolutionPreservingRepresentation n' a b fun v => F v + F' v :=
  .con_101 tm (κ := 2) (by linarith [(analytic_constant_lower_bounds g).2]) (fun i j => mono tm (double_block_equiv.add tm (h i j) (h' i j)) fun _ _ =>
    (two_mul _).ge) l
theorem InvolutionPreservingRepresentation.fg_adjoin_and_is_transcendence_basis (h : InvolutionPreservingRepresentation n a b F) (h' : InvolutionPreservingRepresentation n a b F') (l : n + 1 ≤ n' := by norm_num) : InvolutionPreservingRepresentation n' a b fun v => F v - F' v := by
  simpa only [sub_eq_add_neg] using h.add tm (F' := fun v => -F' v) (fun i j => exi_106 (h' i j)) l
theorem InvolutionPreservingRepresentation.mul {b' m : ℤ} (h : InvolutionPreservingRepresentation n a b F) (h' : InvolutionPreservingRepresentation n' b' c F') (l : n + n' + 1 ≤ m := by norm_num)
    (e : b + b' = 0 := by norm_num) : InvolutionPreservingRepresentation m a c fun v => F v * F' v :=
  .con_101 tm (analytic_constant_lower_bounds g).1 (fun i j => mono tm (pol_100 tm Finset.univ fun k => mono tm (double_block_equiv.mul tm (h i k) (h' k j))
    (w' := fun v => 2 * ((o153732 g : ℝ) ^ (n + n') * ((analytic_jet_coordinates v i i ^ 2) ^ a * (analytic_jet_coordinates v j j ^ 2) ^ c))) fun v wed_100 => by
      have := (analytic_constant_lower_bounds g).2
      rw [mul_mul_mul_comm, ← zpow_add₀ (by positivity), mul_assoc, ← mul_assoc (_ ^ b),
        ← zpow_add₀ (pow_pos (diagonal_jet_bounds wed_100 k).1 2).ne', e, zpow_zero, one_mul]) fun v _ => by
      rw [Finset.card_fin, ← mul_assoc, mul_comm _ (2 : ℝ)]) l
theorem InvolutionPreservingRepresentation.up (h : InvolutionPreservingRepresentation n a b F) : InvolutionPreservingRepresentation (n + 2) a (b + 1) F := fun i j => mono tm (h i j) fun v wed_100 => by
  have := (analytic_constant_lower_bounds g).2
  rw [zpow_add₀ (by positivity), zpow_add_one₀ (pow_pos (diagonal_jet_bounds wed_100 j).1 2).ne', ← mul_assoc (_ ^ a), mul_mul_mul_comm]
  exact le_mul_of_one_le_right (by positivity) (diagonal_jet_bounds wed_100 j).2
theorem InvolutionPreservingRepresentation.up' (h : InvolutionPreservingRepresentation n a b F) : InvolutionPreservingRepresentation (n + 2) (a + 1) b F := (h.T.up tm).T

end double_block_equiv
end PolynomialMatrix_4.P

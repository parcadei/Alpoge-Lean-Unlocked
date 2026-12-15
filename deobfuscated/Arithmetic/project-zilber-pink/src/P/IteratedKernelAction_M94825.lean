module
public import P.NonnegOfInvariantApproximation_M55494

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open Fintype (card)
noncomputable section
variable {S : Type} [Fintype S] {D lo hi : ℕ}

def iterated_kernel_action : {B : ℕ} → (Fin B → S → S → DifferentialHeightData) → (S → DifferentialHeightData) → S → DifferentialHeightData
  | 0, _, v => v
  | _ + 1, IsTerm, v => fun s => ∑ s', IsTerm 0 s s' * iterated_kernel_action (fun c => IsTerm c.succ) v s'

lemma iterated_kernel_succ {B : ℕ} (IsTerm : Fin (B + 1) → S → S → DifferentialHeightData) (v : S → DifferentialHeightData) (s : S) :
    iterated_kernel_action IsTerm v s = ∑ s', IsTerm 0 s s' * iterated_kernel_action (fun c => IsTerm c.succ) v s' := rfl

lemma iterated_kernel_action_step {B : ℕ} (u : S → DifferentialHeightData) (IsTerm : Fin (B + 1) → S → S → DifferentialHeightData) (v : S → DifferentialHeightData) :
    ∑ s, u s * iterated_kernel_action IsTerm v s = ∑ s', (∑ s, u s * IsTerm 0 s s') * iterated_kernel_action (fun c => IsTerm c.succ) v s' := by
  simp only [iterated_kernel_succ, mul_sum, sum_mul, mul_assoc]
  exact sum_comm

lemma sum_fin_succ_eq_sum_cons {n : ℕ} (G : (Fin (n + 1) → S) → DifferentialHeightData) :
    ∑ sg, G sg = ∑ s, ∑ sg : Fin n → S, G (Fin.cons s sg) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => S) _ _ fun _ => rfl).symm

lemma sum_paths_eq_iterated_kernel {B : ℕ} (u : S → DifferentialHeightData) (IsTerm : Fin B → S → S → DifferentialHeightData) (v : S → DifferentialHeightData) :
    ∑ sg : Fin (B + 1) → S, u (sg 0) * v (sg (.last B)) * ∏ c, IsTerm c (sg c.castSucc) (sg c.succ) =
      ∑ s, u s * iterated_kernel_action IsTerm v s := by
  induction B generalizing u with
  | zero => rw [sum_fin_succ_eq_sum_cons]; simp [iterated_kernel_action]
  | succ B ih =>
    rw [iterated_kernel_action_step, ← ih, sum_fin_succ_eq_sum_cons, sum_comm]
    refine sum_congr rfl fun sg _ => ?_
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun s _ => ?_
    simp only [Fin.prod_univ_succ, Fin.cons_zero, ← Fin.succ_last, Fin.cons_succ, Fin.castSucc_zero,
      ← Fin.succ_castSucc]
    ring

lemma iterated_kernel_preserves_support {B : ℕ} {IsTerm : Fin B → S → S → DifferentialHeightData} {v : S → DifferentialHeightData} (h : ∀ c s s', LieSupportProjector lo hi (IsTerm c s s'))
    (wed_100 : ∀ s, LieSupportProjector lo hi (v s)) (s : S) : LieSupportProjector lo hi (iterated_kernel_action IsTerm v s) := by
  induction B generalizing s with
  | zero => exact wed_100 s
  | succ B ih => exact LieSupportProjector.pol_100 fun s' _ => (h 0 s s').mul (ih (fun c => h c.succ) s')

lemma iterated_kernel_size_bound {B g m : ℕ} {IsTerm : Fin B → S → S → DifferentialHeightData} {v : S → DifferentialHeightData} (hS : card S ≤ 2 ^ g)
    (h : ∀ c s s', isi_100 D (IsTerm c s s') ≤ 2 ^ m) (wed_100 : ∀ s, isi_100 D (v s) ≤ 2 ^ m) (s : S) :
    isi_100 D (iterated_kernel_action IsTerm v s) ≤ 2 ^ (B * (g + m) + m) := by
  induction B generalizing s with
  | zero => simpa [iterated_kernel_action] using wed_100 s
  | succ B ih =>
    calc isi_100 D (iterated_kernel_action IsTerm v s)
        ≤ ∑ s', isi_100 D (IsTerm 0 s s' * iterated_kernel_action (fun c => IsTerm c.succ) v s') := differential_height_data_sum_le _ _
      _ ≤ 2 ^ (g + (m + (B * (g + m) + m))) :=
        sum_size_le_pow_two hS fun s' => height_mul_le_pow_add (h 0 s s') (ih (fun c => h c.succ) s')
      _ = 2 ^ ((B + 1) * (g + m) + m) := by congr 1; ring

end
end Ari_102.PolynomialEliminationData

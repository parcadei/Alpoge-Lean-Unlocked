import P.ScaleDominates_M63191
import P.ScaledMulMemFiltration_M32929

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.IntegralValuations.InvariantTensorStabilizer
open Matrix Complex finite_scale_index.L

section
variable {ι : Type} {n : ℕ} (e : Module.Basis ι ℂ (complex_coordinate_condition n ℂ)) {A : transform_compatible n ℂ} {d : ι → ℂ} {w : complex_coordinate_condition n ℂ} {μ : ℂ} {j k : ι}
theorem isolate_weight_component (h : ∀ i, A *ᵥ e i = d i • e i) (w : complex_coordinate_condition n ℂ) (k : ι) : e.repr (A *ᵥ w) k = d k * e.repr w k :=
  LinearMap.congr_fun (e.ext (f₁ := e.coord k ∘ₗ A.mulVecLin) (f₂ := d k • e.coord k) fun i => by
    classical
    simp only [LinearMap.comp_apply, mulVecLin_apply, h, map_smul, LinearMap.smul_apply, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
    split_ifs with q <;> simp [q]) w
theorem repr_eq_zero_of_eigenvalue_ne (h : ∀ i, A *ᵥ e i = d i • e i) (q : A *ᵥ w = μ • w) (n : d k ≠ μ) : e.repr w k = 0 := by
  have := isolate_weight_component e h w k
  rw [q, map_smul, Finsupp.smul_apply, smul_eq_mul] at this
  exact (mul_eq_mul_right_iff.1 this).resolve_left n.symm
theorem tendsto_of_flat_valuation_transfer (h : ∀ k, k ≠ j → e.repr w k = 0) : w = e.repr w j • e j := e.repr.injective (Finsupp.ext fun k => by
  classical
  rw [map_smul, Finsupp.smul_apply, e.repr_self, Finsupp.single_apply]
  split_ifs with q
  · simp [q]
  · simp [h k (Ne.symm q)])
theorem matrix_ext_of_eval_eq {B : transform_compatible n ℂ} (h : ∀ i, A *ᵥ e i = B *ᵥ e i) : A = B :=
  ext_iff_mulVec.2 (LinearMap.congr_fun (e.ext (f₁ := A.mulVecLin) (f₂ := B.mulVecLin) h))
end

variable {D : IsHypersurfacePresentation} {r : ℕ} {e : Module.Basis (Fin r × Fin 3) ℂ (complex_coordinate_condition D.n ℂ)} {σ τ : Fin r} {w : complex_coordinate_condition D.n ℂ}
def wt (σ : Fin r) (i : Fin r × Fin 3) : ℂ := if σ = i.1 then 1 - (i.2.1 : ℂ) else 0
theorem term_eq_of_weight_eq (σ : Fin r) (a : Fin 3) : wt σ (σ, a) = 1 - (a.1 : ℂ) := if_pos rfl
theorem differential_height_of_local {i : Fin r × Fin 3} (h : σ ≠ i.1) : wt σ i = 0 := if_neg h
theorem nz {a : Fin 3} (n : a ≠ 1) : 1 - (a.1 : ℂ) ≠ 0 := fun z => n (Fin.ext (Nat.cast_eq_one.1 (sub_eq_zero.1 z).symm))
def exists_integral_commutator_expansion (c : ℂ) (p q : Fin 3 → ℂ) : Fin 3 → ℂ := ![p 1 * q 0 - p 0 * q 1, c * (p 0 * q 2 - p 2 * q 0), p 2 * q 1 - p 1 * q 2]
variable (e) in
def is_adjoint_weight_basis : Prop := ∀ σ i, ad D.L ℂ (e (σ, 1)) *ᵥ e i = wt σ i • e i
variable (e) in
def exi_110 (σ : Fin r) (p : Fin 3 → ℂ) : complex_coordinate_condition D.n ℂ := p 0 • e (σ, 0) + p 1 • e (σ, 1) + p 2 • e (σ, 2)
theorem exists_simultaneous_etale_lift (x : complex_coordinate_condition D.n ℂ) : ∃ p : Fin r → Fin 3 → ℂ, x = ∑ σ, exi_110 e σ (p σ) := ⟨fun σ a => e.repr x (σ, a),
  (e.sum_repr x).symm.trans ((Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun _ _ => Fin.sum_univ_three _))⟩
variable (h : is_adjoint_weight_basis e)
include h
theorem ad_bracket_weight_add (σ i j) : ad D.L ℂ (e (σ, 1)) *ᵥ ad D.L ℂ (e i) *ᵥ e j = (wt σ i + wt σ j) • ad D.L ℂ (e i) *ᵥ e j := by
  have := congrArg (· *ᵥ e j) (ad_mul_vec_eq_commutator (L := D.L) (e (σ, 1)) (e i))
  simp only [h σ, ad_smul_of_comm_ring, smul_mulVec, sub_mulVec, ← mulVec_mulVec, mulVec_smul] at this
  rw [add_smul]
  exact (eq_sub_iff_add_eq.1 this).symm
theorem blm_100 (n : σ ≠ τ) (a b : Fin 3) : ad D.L ℂ (e (σ, a)) *ᵥ e (τ, b) = 0 := by
  rcases eq_or_ne a 1 with rfl | p
  · rw [h, differential_height_of_local n, zero_smul]
  rcases eq_or_ne b 1 with rfl | q
  · rw [ad_mul_vec_eq_neg_swap, h, differential_height_of_local n.symm, zero_smul, neg_zero]
  refine e.forall_coord_eq_zero_iff.1 fun k => ?_
  rcases eq_or_ne σ k.1 with rfl | s
  · exact repr_eq_zero_of_eigenvalue_ne e (h τ) (ad_bracket_weight_add h τ _ _) (by rw [differential_height_of_local n.symm, differential_height_of_local (i := (k.1, a)) n.symm, term_eq_of_weight_eq, zero_add]; exact (nz q).symm)
  · exact repr_eq_zero_of_eigenvalue_ne e (h σ) (ad_bracket_weight_add h σ _ _) (by rw [differential_height_of_local s, differential_height_of_local (i := (τ, b)) n, term_eq_of_weight_eq, add_zero]; exact (nz p).symm)
theorem tor (z : ∀ σ, ad D.L ℂ (e (σ, 1)) *ᵥ w = 0) : (∀ k : _ × _, k.2 ≠ 1 → e.repr w k = 0) ∧
    ∀ σ a, ad D.L ℂ w *ᵥ e (σ, a) = (e.repr w (σ, 1) * (1 - (a.1 : ℂ))) • e (σ, a) := by
  have a : ∀ k : _ × _, k.2 ≠ 1 → e.repr w k = 0 := fun k n =>
    repr_eq_zero_of_eigenvalue_ne e (h k.1) ((z _).trans (zero_smul ℂ w).symm) ((term_eq_of_weight_eq k.1 k.2).trans_ne (nz n))
  refine ⟨a, fun σ b => ?_⟩
  conv_lhs => rw [← e.sum_repr w, ad_sum_1, sum_mulVec]
  rw [Finset.sum_eq_single (σ, 1) (fun k _ n => ?_) (by simp), ad_smul_of_comm_ring, smul_mulVec, h, term_eq_of_weight_eq, smul_smul]
  rw [ad_smul_of_comm_ring, smul_mulVec]
  rcases eq_or_ne k.2 1 with q | q
  · exact smul_eq_zero_of_right _ (blm_100 h (fun s => n (Prod.ext s q)) k.2 b)
  · exact smul_eq_zero_of_left (a k q) _
theorem adjoint_eigenvector_criterion (z : ∀ σ, ad D.L ℂ (e (σ, 1)) *ᵥ w = 0) (q : ∀ τ, σ ≠ τ → ad D.L ℂ w *ᵥ e (τ, 0) = 0) :
    w = e.repr w (σ, 1) • e (σ, 1) := tendsto_of_flat_valuation_transfer e fun ⟨τ, a⟩ n => by
  rcases eq_or_ne a 1 with rfl | p
  · simpa [e.ne_zero] using ((tor h z).2 τ 0).symm.trans (q τ fun s => n (by rw [s]))
  · exact (tor h z).1 _ p
theorem exists_uniform_scalar_family : ∃ c : Fin r → ℂ, ∀ p q : Fin r → Fin 3 → ℂ,
    ad D.L ℂ (∑ σ, exi_110 e σ (p σ)) *ᵥ ∑ σ, exi_110 e σ (q σ) = ∑ σ, exi_110 e σ (exists_integral_commutator_expansion (c σ) (p σ) (q σ)) := by
  choose c hc using fun σ => (⟨_, adjoint_eigenvector_criterion h (fun τ => by
      rw [ad_bracket_weight_add h]
      rcases eq_or_ne τ σ with rfl | n
      · rw [term_eq_of_weight_eq, term_eq_of_weight_eq]; norm_num
      · rw [differential_height_of_local n, differential_height_of_local n, add_zero, zero_smul]) fun τ n => by
      rw [ad_mul_vec_eq_commutator, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, blm_100 h n, blm_100 h n, mulVec_zero, mulVec_zero, sub_zero]⟩ :
    ∃ c : ℂ, ad D.L ℂ (e (σ, 0)) *ᵥ e (σ, 2) = c • e (σ, 1))
  refine ⟨c, fun p q => ?_⟩
  rw [ad_sum_1, sum_mulVec]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have a : ad D.L ℂ (e (σ, 1)) *ᵥ e (σ, 0) = e (σ, 0) := by rw [h, term_eq_of_weight_eq]; simp
  have b : ad D.L ℂ (e (σ, 1)) *ᵥ e (σ, 2) = -e (σ, 2) := by rw [h, term_eq_of_weight_eq]; norm_num
  rw [mulVec_sum, Finset.sum_eq_single σ (fun τ _ n => by
    simp only [exi_110, ad_add_3, ad_smul_of_comm_ring, add_mulVec, smul_mulVec, mulVec_add, mulVec_smul, blm_100 h n.symm, smul_zero, add_zero]) (by simp)]
  simp only [exi_110, ad_add_3, ad_smul_of_comm_ring, add_mulVec, smul_mulVec, mulVec_add, mulVec_smul, ad_mul_vec_self_1, a, b, hc, exists_integral_commutator_expansion, cons_val,
    ad_mul_vec_eq_neg_swap (e (σ, 0)) (e (σ, 1)), ad_mul_vec_eq_neg_swap (e (σ, 2)) (e (σ, 1)), ad_mul_vec_eq_neg_swap (e (σ, 2)) (e (σ, 0))]
  module
theorem matrix_lift_compatibility (x u v : complex_coordinate_condition D.n ℂ) : ad D.L ℂ x *ᵥ ad D.L ℂ (ad D.L ℂ x *ᵥ u) *ᵥ ad D.L ℂ x *ᵥ v = 0 := by
  obtain ⟨c, hc⟩ := exists_uniform_scalar_family h
  obtain ⟨x, rfl⟩ := exists_simultaneous_etale_lift (e := e) x
  obtain ⟨u, rfl⟩ := exists_simultaneous_etale_lift (e := e) u
  obtain ⟨v, rfl⟩ := exists_simultaneous_etale_lift (e := e) v
  rw [hc, hc, hc, hc]
  exact Finset.sum_eq_zero fun σ _ => by simp only [exi_110, exists_integral_commutator_expansion, cons_val]; module
theorem exists_commuting_diagonal_operator (a : Fin r → ℂ) : ∃ Ω : transform_compatible D.n ℂ, (∀ x, Ω * ad D.L ℂ x = ad D.L ℂ x * Ω) ∧ ∀ i, Ω *ᵥ e i = a i.1 • e i := by
  obtain ⟨c, hc⟩ := exists_uniform_scalar_family h
  obtain ⟨Ω, q⟩ : ∃ Ω : transform_compatible D.n ℂ, ∀ i, Ω *ᵥ e i = a i.1 • e i := ⟨LinearMap.toMatrix' (e.constr ℂ fun i => a i.1 • e i),
    fun i => (LinearMap.toMatrix'_mulVec _ _).trans (e.constr_basis ℂ _ i)⟩
  have s : ∀ p : Fin r → Fin 3 → ℂ, Ω *ᵥ ∑ σ, exi_110 e σ (p σ) = ∑ σ, exi_110 e σ (a σ • p σ) := fun p => by
    simp only [mulVec_sum, exi_110, mulVec_add, mulVec_smul, q, smul_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  refine ⟨Ω, fun x => ext_iff_mulVec.2 fun y => ?_, q⟩
  obtain ⟨x, rfl⟩ := exists_simultaneous_etale_lift (e := e) x
  obtain ⟨y, rfl⟩ := exists_simultaneous_etale_lift (e := e) y
  rw [← mulVec_mulVec, ← mulVec_mulVec, hc, s, s, hc]
  exact Finset.sum_congr rfl fun σ _ => by simp only [exi_110, exists_integral_commutator_expansion, cons_val, Pi.smul_apply, smul_eq_mul]; module
theorem mul_vec_basis_eq_smul {Ω : transform_compatible D.n ℂ} (c : ∀ x, Ω * ad D.L ℂ x = ad D.L ℂ x * Ω) (i : Fin r × Fin 3) :
    Ω *ᵥ e i = e.repr (Ω *ᵥ e (i.1, 1)) (i.1, 1) • e i := by
  obtain ⟨σ, a⟩ := i
  have k : ∀ x y, ad D.L ℂ (Ω *ᵥ x) *ᵥ y = Ω *ᵥ ad D.L ℂ x *ᵥ y := fun x y => by
    rw [ad_mul_vec_eq_neg_swap, mulVec_mulVec, ← c, ← mulVec_mulVec, ad_mul_vec_eq_neg_swap x, mulVec_neg]
  have z : ∀ τ, ad D.L ℂ (e (τ, 1)) *ᵥ Ω *ᵥ e (σ, 1) = 0 := fun τ => by
    rw [ad_mul_vec_eq_neg_swap, k, h]; simp [wt]
  rcases eq_or_ne a 1 with rfl | n
  · exact adjoint_eigenvector_criterion h z fun τ q => by rw [k, blm_100 h q, mulVec_zero]
  have := (tor h z).2 σ a
  rw [k, h, term_eq_of_weight_eq, mulVec_smul, mul_comm, mul_smul] at this
  exact smul_right_injective _ (nz n) this
theorem exists_eigenvalue_of_fixes_basis {g : transform_compatible D.n ℂ} (a : SurjectiveParabolicLieEndomorphism D.L g) (f : ∀ σ, g *ᵥ e (σ, 1) = e (σ, 1)) (i : Fin r × Fin 3) : ∃ l : ℂ, g *ᵥ e i = l • e i := by
  obtain ⟨σ, b⟩ := i
  rcases eq_or_ne b 1 with rfl | n
  · exact ⟨1, (f σ).trans (one_smul _ _).symm⟩
  refine ⟨_, tendsto_of_flat_valuation_transfer e fun ⟨τ, c⟩ q => repr_eq_zero_of_eigenvalue_ne e (h σ) (μ := 1 - (b.1 : ℂ)) (by rw [← f σ, ← a.exists_integral_commutator_expansion, h, term_eq_of_weight_eq, mulVec_smul]) ?_⟩
  rcases eq_or_ne σ τ with rfl | s
  · exact fun z => q (Prod.ext rfl (Fin.ext (Nat.cast_injective (sub_right_injective ((term_eq_of_weight_eq _ _).symm.trans z)))))
  · exact (differential_height_of_local s).trans_ne (nz n).symm

end finite_scale_index.IntegralValuations.InvariantTensorStabilizer

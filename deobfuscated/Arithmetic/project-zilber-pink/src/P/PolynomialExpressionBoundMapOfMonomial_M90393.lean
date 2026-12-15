import Mathlib

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.extended_lie_algebra
open Polynomial TensorProduct

theorem polynomial_expression_bound_map_of_monomials {R M ι : Type} [CommRing R] [IsDomain R] [ValuationRing R] [AddCommGroup M] [Module R M] [Fintype ι]
    (aeval_mem_span_of_quotient_span : ∀ (r : R) (x : M), r • x = 0 → r = 0 ∨ x = 0) (𝒢 : Set (R → R)) (z : ∀ σ ∈ 𝒢, σ 0 = 0) (m : ι → M) (r : M)
    (h : ∀ σ ∈ 𝒢, ∀ c : ι → R, ∑ i, c i • m i = r → ∑ i, σ (c i) • m i = r) (e : ∃ c : ι → R, ∑ i, c i • m i = r) :
    ∃ c : ι → R, ∑ i, c i • m i = r ∧ ∀ σ ∈ 𝒢, ∀ i, σ (c i) = c i := by
  classical
  obtain ⟨c, hc, exi_136⟩ := (measure fun c : ι → R => (Finset.univ.filter (c · ≠ 0)).card).wf.has_min _ e
  refine ⟨c, hc, fun σ s i => by_contra fun n => ?_⟩
  obtain ⟨k, -, hk⟩ : ∃ k ∈ Finset.univ, ∀ j ∈ Finset.univ, σ (c k) - c k ∣ σ (c j) - c j := by
    refine Finset.Nonempty.cons_induction (fun a => ⟨a, by simp, by simp⟩) (fun a t _ _ ⟨k, m, u⟩ => ?_) ⟨i, Finset.mem_univ i⟩
    rcases ValuationRing.dvd_total (σ (c k) - c k) (σ (c a) - c a) with w | w
    · exact ⟨k, by simp [m], (Finset.forall_mem_cons _ _).2 ⟨w, u⟩⟩
    · exact ⟨a, by simp, (Finset.forall_mem_cons _ _).2 ⟨dvd_rfl, fun j m => w.trans (u j m)⟩⟩
  choose d hd using fun j => hk j (Finset.mem_univ j)
  have com_109 : σ (c k) - c k ≠ 0 := fun e => n (sub_eq_zero.1 (by rw [hd i, e, zero_mul]))
  have d0 : ∑ j, d j • m j = 0 := (aeval_mem_span_of_quotient_span _ _ (by
    simp only [Finset.smul_sum, smul_smul, ← hd, sub_smul, Finset.sum_sub_distrib, h σ s c hc, show ∑ i, c i • m i = r from hc,
      sub_self])).resolve_left com_109
  refine exi_136 (fun j => c j - c k * d j) (by
    show ∑ j, _ = r
    simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, d0, smul_zero, sub_zero]; exact hc)
    (Finset.card_lt_card ⟨fun j u => ?_, fun u => ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at u ⊢
    intro e
    have := hd j
    rw [e, z σ s, sub_zero] at this
    exact u (by rw [e, (mul_eq_zero.1 this.symm).resolve_left com_109]; simp)
  · have := u (Finset.mem_filter.2 ⟨Finset.mem_univ k, fun e => com_109 (by rw [e, z σ s, sub_zero])⟩)
    exact (Finset.mem_filter.1 this).2 (by simp [← mul_left_cancel₀ com_109 ((mul_one _).trans (hd k))])

section
variable {G B : Type} [Group G] [CommRing B] [MulSemiringAction G B] {C : Subring B} (fx : ∀ b, (∀ g : G, g • b = b) → b ∈ C)
include fx
theorem rat_linear_map_mem_lie_subalgebra {ι : Type} [Fintype ι] [MulAction G ι] (P : ι → B[X]) (h : ∀ (g : G) i, g • P i = P (g • i)) (n : ℕ) :
    (∑ i, P i).coeff n ∈ C ∧ (∏ i, P i).coeff n ∈ C := by
  refine ⟨fx _ fun g => ?_, fx _ fun g => ?_⟩ <;> rw [← coeff_smul]
  · rw [Finset.smul_sum, ← Equiv.sum_comp (MulAction.toPerm g) P]; simp only [h, MulAction.toPerm_apply]
  · rw [Finset.smul_prod', ← Equiv.prod_comp (MulAction.toPerm g) P]; simp only [h, MulAction.toPerm_apply]
omit fx in
theorem inj_on_fst_orbit {a b : B} (h : ∀ g : G, g • a = a → g • b = b) : Set.InjOn Prod.fst (MulAction.orbit G (a, b)) := by
  rintro _ ⟨g, rfl⟩ _ ⟨g', rfl⟩ e
  exact Prod.ext e (inv_smul_eq_iff.1 ((mul_smul _ _ _).symm.trans (h _ ((mul_smul _ _ _).trans (inv_smul_eq_iff.2 e)))))
omit fx in
theorem exists_stable_bounded_residue_set {a b : B} (f : (MulAction.orbit G a).Finite) (h : ∀ g : G, g • a = a → g • b = b) :
    (MulAction.orbit G (a, b)).Finite :=
  .of_finite_image (f.subset (by rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩; exact ⟨g, rfl⟩)) (inj_on_fst_orbit h)
theorem polynomial_growth_and_local_extension {a b : B} (m : a ∈ C) (f : (MulAction.orbit G a).Finite) (h : ∀ g : G, g • a = a → g • b = b) (T : Submonoid B)
    (t : ∀ g : G, g • a ≠ a → a - g • a ∈ T) : ∃ t ∈ T, t * b ∈ C := by
  classical
  haveI := (exists_stable_bounded_residue_set f h).fintype
  let o : MulAction.orbit G (a, b) := ⟨_, MulAction.mem_orbit_self _⟩
  have k := fun n => (rat_linear_map_mem_lie_subalgebra fx (fun w : MulAction.orbit G (a, b) => .C w.1.2 * ∏ w' ∈ Finset.univ.erase w, (X - .C w'.1.1))
    (fun g w => by
      rw [smul_mul', smul_C, Finset.smul_prod']
      exact congrArg _ (Finset.prod_equiv (MulAction.toPerm g) (by simp) fun _ _ => by rw [smul_sub, smul_X, smul_C]; rfl)) n).1
  refine ⟨∏ w ∈ Finset.univ.erase o, (a - w.1.1), prod_mem fun ⟨_, g, rfl⟩ u => t g fun e =>
    (Finset.mem_erase.1 u).1 (Subtype.ext (Prod.ext e (h g e))), ?_⟩
  have := eval_mem_intermediate_field k m
  rw [eval_finset_sum, Finset.sum_eq_single o (fun w _ n => by
    rw [eval_mul, eval_prod, Finset.prod_eq_zero (Finset.mem_erase.2 ⟨n.symm, Finset.mem_univ o⟩) (by simp [o]), mul_zero]) (by simp)] at this
  simpa [eval_prod, mul_comm] using this
where eval_mem_intermediate_field {P : B[X]} {a : B} (k : ∀ n, P.coeff n ∈ C) (m : a ∈ C) : P.eval a ∈ C :=
  eval_eq_sum_range (p := P) a ▸ sum_mem fun n _ => mul_mem (k n) (pow_mem m n)
end

theorem exists_theta_mem_mul_with_smul_identity {B : Type} [CommRing B] (C : Subring B) [Module.Finite C B] [Algebra.FormallyUnramified C B]
    (h : ∀ (k : Type) [CommRing k] [IsDomain k] (x y : B →+* k), (∀ c ∈ C, x c = y c) → x = y) : C = ⊤ := by
  obtain ⟨t, a, b⟩ := Algebra.FormallyUnramified.iff_exists_tensorProduct.1 (inferInstance : Algebra.FormallyUnramified C B)
  have u : IsUnit t := by
    by_contra n
    obtain ⟨q, m, l⟩ := Ideal.exists_le_maximal (.span {t}) (mt Ideal.span_singleton_eq_top.1 n)
    let x := (Ideal.Quotient.mk q).comp (Algebra.TensorProduct.includeLeftRingHom (R := C) (A := B) (B := B))
    have e := h _ x ((Ideal.Quotient.mk q).comp (Algebra.TensorProduct.includeRight (R := C) (A := B) (B := B)).toRingHom) fun c m =>
      congrArg (Ideal.Quotient.mk q) (Algebra.TensorProduct.tmul_one_eq_one_tmul (⟨c, m⟩ : C))
    have k : ∀ w, Ideal.Quotient.mk q w = x (Algebra.TensorProduct.lmul' C w) := fun w => by
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add _ _ u v => simp only [map_add, u, v]
      | tmul u v =>
        rw [Algebra.TensorProduct.lmul'_apply_tmul, map_mul, RingHom.congr_fun e v]
        exact (congrArg _ (by simp)).trans (map_mul _ (u ⊗ₜ 1) (1 ⊗ₜ v))
    exact zero_ne_one ((Ideal.Quotient.eq_zero_iff_mem.2 (l (Ideal.mem_span_singleton_self t))).symm.trans (by rw [k, b, map_one]))
  have : Algebra.IsEpi C B := (Algebra.isEpi_iff_forall_one_tmul_eq C B).2 fun s => sub_eq_zero.1 (u.mul_left_eq_zero.1 (a s))
  exact top_unique fun b _ => let ⟨c, e⟩ := Algebra.isEpi_iff_surjective_algebraMap_of_finite.1 this b; e ▸ c.2

section
open MvPolynomial
variable {B ι : Type} [CommRing B] [Fintype ι] [DecidableEq ι] (b : ι → B)
def tendsto_diagonal_of_uniform (G : MvPolynomial ι ℤ) : Option ι → B := fun o => aeval b (o.elim G fun j => pderiv j G)
theorem single_mem_span_of_span_top (Q : Subring B) [Algebra.FormallyUnramified Q B] (g : Q ⊔ Subring.closure (Set.range b) = ⊤) (i : ι) :
    Pi.single (some i) 1 ∈ Submodule.span Q (Set.range (tendsto_diagonal_of_uniform b)) := by
  let Adj_101 := Submodule.span Q (Set.range (tendsto_diagonal_of_uniform b))
  let mu : (Option ι → B) → (Option ι → B) → Option ι → B := fun v w o => o.elim (v none * w none) fun _ => v none * w o + w none * v o
  have scaled_det_eq_of_mem_span : ∀ v ∈ Adj_101, ∀ w ∈ Adj_101, mu v w ∈ Adj_101 := fun v wed_100 w hw => by
    induction wed_100, hw using Submodule.span_induction₂ with
    | mem_mem _ _ u u' =>
      obtain ⟨G, rfl⟩ := u
      obtain ⟨G', rfl⟩ := u'
      exact Submodule.subset_span ⟨G * G', funext fun o => by cases o <;> simp [tendsto_diagonal_of_uniform, mu]⟩
    | zero_left => convert Adj_101.zero_mem; ext o; cases o <;> simp [mu]
    | zero_right => convert Adj_101.zero_mem; ext o; cases o <;> simp [mu]
    | add_left _ _ _ _ _ _ u u' => convert Adj_101.add_mem u u'; ext o; cases o <;> simp [mu] <;> ring
    | add_right _ _ _ _ _ _ u u' => convert Adj_101.add_mem u u'; ext o; cases o <;> simp [mu] <;> ring
    | smul_left r _ _ _ _ u => convert Adj_101.smul_mem r u; ext o; cases o <;> simp [mu]
    | smul_right r _ _ _ _ u => convert Adj_101.smul_mem r u; ext o; cases o <;> simp [mu]
  have def_101 : Pi.single none 1 ∈ Adj_101 := Submodule.subset_span ⟨1, funext fun o => by cases o <;> simp [tendsto_diagonal_of_uniform]⟩
  have h_loc_3758 : ∀ j, tendsto_diagonal_of_uniform b (X j) ∈ Adj_101 := fun j => Submodule.subset_span ⟨_, rfl⟩
  let T : Subring B :=
    { carrier := {a | ∃ v ∈ Adj_101, v none = a}
      mul_mem' := fun ⟨v, m, e⟩ ⟨w, m', e'⟩ => ⟨_, scaled_det_eq_of_mem_span v m w m', e ▸ e' ▸ rfl⟩
      one_mem' := ⟨_, def_101, by simp⟩
      add_mem' := fun ⟨v, m, e⟩ ⟨w, m', e'⟩ => ⟨_, add_mem m m', e ▸ e' ▸ rfl⟩
      zero_mem' := ⟨0, zero_mem _, rfl⟩
      neg_mem' := fun ⟨v, m, e⟩ => ⟨_, neg_mem m, e ▸ rfl⟩ }
  have ht : ∀ a, a ∈ T := fun a => (g.ge.trans (sup_le (c := T) (fun q m => ⟨_, Adj_101.smul_mem ⟨q, m⟩ def_101, by simp [Subring.smul_def]⟩)
    (Subring.closure_le.2 (Set.range_subset_iff.2 fun j => ⟨_, h_loc_3758 j, by simp [tendsto_diagonal_of_uniform]⟩)))) trivial
  choose s s1 s2 using ht
  let N : Submodule B (Option ι → B) :=
    { carrier := {v | v ∈ Adj_101 ∧ v none = 0}
      add_mem' := fun u v => ⟨add_mem u.1 v.1, by simp [u.2, v.2]⟩
      zero_mem' := ⟨zero_mem _, rfl⟩
      smul_mem' := fun a v u => ⟨by convert scaled_det_eq_of_mem_span _ (s1 a) v u.1; ext o; cases o <;> simp [mu, s2, u.2], by simp [u.2]⟩ }
  let δ : (Option ι → B) →ₗ[B] _ := N.mkQ ∘ₗ (.id - LinearMap.single B _ none ∘ₗ .proj none)
  have k : ∀ v ∈ Adj_101, δ (s (v none)) = δ v := fun v m => (Submodule.Quotient.eq N).2 (by
    have : s (v none) - v ∈ N := ⟨sub_mem (s1 (v none)) m, by simp [s2]⟩
    simpa [s2] using this)
  let D : Derivation Q B _ := .mk' ⟨⟨fun a => δ (s a), fun a a' => by rw [← map_add, ← k _ (add_mem (s1 a) (s1 a'))]; simp [s2]⟩,
    fun q a => by rw [RingHom.id_apply, ← δ.map_smul_of_tower, ← k _ (Adj_101.smul_mem q (s1 a))]; simp [s2]⟩ fun a a' => by
      have := k _ (scaled_det_eq_of_mem_span _ (s1 a) _ (s1 a'))
      simp only [mu, Option.elim_none, s2] at this
      refine this.trans (Eq.trans (congrArg N.mkQ ?_) (by rw [map_add, map_smul, map_smul]; rfl : δ (a • s a' + a' • s a) = _))
      ext o; cases o <;> simp
  have e : D (b i) = 0 := by rw [← D.liftKaehlerDifferential_comp_D, Subsingleton.elim (KaehlerDifferential.D _ _ _) 0, map_zero]
  have := k _ (h_loc_3758 i)
  rw [show tendsto_diagonal_of_uniform b (X i) none = b i by simp [tendsto_diagonal_of_uniform]] at this
  convert ((Submodule.Quotient.mk_eq_zero N).1 (this.symm.trans e)).1
  ext o; cases o <;> simp [tendsto_diagonal_of_uniform, pderiv_X, Pi.single_apply, eq_comm]
theorem derivation_polynomial_chain_rule_1 {R M : Type} [CommRing R] [Algebra R B] [AddCommGroup M] [Module R M] [Module B M] (D : Derivation R B M)
    (G : MvPolynomial ι ℤ) : D (tendsto_diagonal_of_uniform b G none) = ∑ j, tendsto_diagonal_of_uniform b G (some j) • D (b j) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [tendsto_diagonal_of_uniform]
  | add _ _ u v => simp only [tendsto_diagonal_of_uniform, Option.elim, map_add, add_smul, Finset.sum_add_distrib] at u v ⊢; rw [u, v]
  | mul_X _ i u =>
    simp only [tendsto_diagonal_of_uniform, Option.elim] at u ⊢
    simp [u, add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul, pderiv_X, Pi.single_apply, apply_ite, ite_smul]
end

end finite_scale_index.extended_lie_algebra

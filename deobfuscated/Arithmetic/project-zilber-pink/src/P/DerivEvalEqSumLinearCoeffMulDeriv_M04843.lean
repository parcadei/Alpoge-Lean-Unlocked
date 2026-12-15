import P.DistLeOfRareResidueError_M86397
import P.ExistsGluedResidueData_M38800

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.BoundedLieFiltration
open Matrix
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l p m : ℕ} {H : WeightedLieBasis n l} {μ : Fin l → ℤ} {Λ : growth_subalgebra.IntegralLieBracketBasis l} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
  {a : ScaledLaurentMonomialData n m R} {x x' : R →+* A} {Y G G' : transform_compatible n A} {φ : A →+* A} {ψ : B →+* B}

theorem both {Q Q' : ∀ (_ : ℕ) {n l : ℕ}, WeightedLieBasis n l → (Fin l → ℤ) → growth_subalgebra.IntegralLieBracketBasis l → Prop} (h : uniform_paired_coordinate_condition fun p _ _ H μ Λ _ => Q p H μ Λ)
    (h' : uniform_paired_coordinate_condition fun p _ _ H μ Λ _ => Q p H μ Λ → Q' p H μ Λ) : uniform_paired_coordinate_condition fun p _ _ H μ Λ _ => Q' p H μ Λ := fun n l H s =>
  let ⟨c, c0, a⟩ := h n l H s
  let ⟨c', _, b⟩ := h' n l H s
  ⟨c + c', by omega, fun Λ p μ hp e w => b Λ p μ hp (by omega) w (a Λ p μ hp (by omega) w)⟩
theorem self_adjoint_lie_projection_map {I : Ideal A} {J : Ideal B} (h : SelfAdjointLieProjection H a I x x' Y) (τ : A →+* B) (e : I ≤ J.comap τ) :
    SelfAdjointLieProjection H a J (τ.comp x) (τ.comp x') (Y.map τ) := by
  obtain ⟨h, q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := h
  refine ⟨fun f => map_sub τ _ _ ▸ e (h f), τ ∘ q, fun K => by simpa using congrArg τ (bracket_quadratic_form_le K), fun k => (definable_formula_exists_arrays k).mono fun N c i j => ?_⟩
  have := Ideal.le_comap_pow τ k (Ideal.pow_right_mono e k (c i j))
  simpa [Matrix.sum_apply] using this
theorem pow_le_restrict_scalars (τ : A →+* B) : Ideal.span {(p : A)} ≤ (Ideal.span {(p : B)}).comap τ :=
  (Ideal.span_singleton_le_iff_mem _).2 (by rw [Ideal.mem_comap, map_natCast]; exact Ideal.mem_span_singleton_self _)
theorem map_eval_specialization (h : ControlledFiberMap p H a φ x G) (τ : A →+* B) (e : ψ.comp τ = τ.comp φ) : ControlledFiberMap p H a ψ (τ.comp x) (G.map τ) := by
  obtain ⟨Y, y, rfl⟩ := h
  exact ⟨_, by rw [← RingHom.comp_assoc, e]; exact self_adjoint_lie_projection_map y τ (pow_le_restrict_scalars τ), Matrix.map_mul⟩
theorem invariant_family_map {k : transform_compatible n A} (h : Inv_100 p H μ Λ a φ G x k) (τ : A →+* B) (e : ψ.comp τ = τ.comp φ) :
    Inv_100 p H μ Λ a ψ (G.map τ) (τ.comp x) (k.map τ) :=
  ⟨map_aeval_matrix h.1 τ, induced_homology_map h.2.1 τ, let ⟨_, b, c⟩ := h.2.2; ⟨_, map_eval_specialization b τ e, map_of_intertwining c τ e⟩⟩
theorem deriv_eval_eq_sum_linear_coeff_mul_deriv (hp : p.Prime) (o : 3 < p) (P : comm_ring_condition p A) : BoundedMatrixComparison p (Ideal.span {(p : A)}) p := by
  have := P.2
  have m := Ideal.mem_span_singleton_self (p : A)
  obtain ⟨q, h⟩ := finite_scale_index.SelfAdjointLieProjection.deriv_eval_eq_sum_linear_coeff_mul_deriv hp m (by omega)
  refine ⟨P.1, P.1, P.2, m, m, q, fun j => (h j).1, fun j => Ideal.mem_span_singleton.2 ((dvd_pow_self _ (by omega)).trans (h _).2),
    fun k => (Filter.eventually_ge_atTop (2 * k)).mono fun j e => ?_⟩
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact (pow_dvd_pow _ (by omega)).trans (h j).2
theorem prime_ring_of_add_equiv_fun {ι : Type} (e : B ≃+ (ι → A)) (P : comm_ring_condition p A) : comm_ring_condition p B := by
  have := P.2
  have s : ∀ (k : ℕ) b i, e ((k : B) * b) i = k * e b i := fun k b i => by rw [← nsmul_eq_mul, map_nsmul, Pi.smul_apply, nsmul_eq_mul]
  have d : ∀ (k : ℕ) b b', b ≡ b' [SMOD (Ideal.span {(p : B)} ^ k • ⊤ : Submodule B B)] ↔
      ∀ i, e b i ≡ e b' i [SMOD (Ideal.span {(p : A)} ^ k • ⊤ : Submodule A A)] := fun k b b' => by
    simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton, ← Nat.cast_pow,
      ← Pi.sub_apply, ← map_sub]
    refine ⟨fun ⟨c, h⟩ i => ⟨_, h ▸ s _ c i⟩, fun h => ?_⟩
    choose c h using h
    exact ⟨e.symm c, e.injective (funext fun i => by rw [s, h, e.apply_symm_apply])⟩
  have h1 : IsHausdorff (Ideal.span {(p : B)}) B := ⟨fun b h => e.injective (funext fun i =>
    IsHausdorff.eq_iff_smodEq.2 fun k => (d k _ _).1 (h k) i)⟩
  have h2 : IsPrecomplete (Ideal.span {(p : B)}) B := ⟨fun f h => by
    choose L hL using fun i => IsPrecomplete.prec (I := Ideal.span {(p : A)}) inferInstance (f := fun k => e (f k) i)
      fun c => (d _ _ _).1 (h c) i
    exact ⟨e.symm L, fun k => (d _ _ _).2 fun i => by rw [e.apply_symm_apply]; exact hL i k⟩⟩
  exact ⟨(Commute.isRegular_iff (Commute.all _)).2 fun b b' h => e.injective (funext fun i =>
    P.1.left ((s p b i).symm.trans ((congrArg (e · i) h).trans (s p b' i)))), ⟨⟩⟩
variable (p H μ Λ a) in
def exists_unique_controlled_fiber_map_of_lift : Prop := ∀ (A : Type) [CommRing A] (φ : A →+* A) x, comm_ring_condition p A → Lift p φ → (∃! G, ControlledFiberMap p H a φ x G) ∧
  ∀ G, ControlledFiberMap p H a φ x G → differential_family_bound p H μ Λ G ∧ (∀ d : Derivation ℤ A A, differential_transform_compatible H a a d x (φ.comp x) G) ∧
    ∀ x' G' Y, ControlledFiberMap p H a φ x' G' → SelfAdjointLieProjection H a (Ideal.span {(p : A)}) x x' Y → com_120 φ G G' Y

end finite_scale_index.RankedValueSpace.BoundedLieFiltration

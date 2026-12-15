import P.DistLeOfRareResidueError_M06471
import P.IsolateWeightComponent_M45588

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.BinaryPolynomial_1.PlaneCurveParametrizationData
open LieAlgebra LieModule Module W Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {𝔤 ι : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [Fintype ι] [DecidableEq ι]
theorem trace_span_of_paired_scalars {K : Type} [Field K] {s : Set (Matrix ι ι K)} {W : Submodule K (ι → K)} (h : ∀ a ∈ s, ∀ w ∈ W, a *ᵥ w ∈ W) {b}
    (m : b ∈ Algebra.adjoin K s) : ∀ w ∈ W, b *ᵥ w ∈ W := by
  induction m using Algebra.adjoin_induction with
  | mem x m => exact h x m
  | algebraMap r => intro w m; rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; exact W.smul_mem r m
  | add x y _ _ p q => intro w m; rw [add_mulVec]; exact add_mem (p w m) (q w m)
  | mul x y _ _ p q => intro w m; rw [← mulVec_mulVec]; exact p _ (q w m)
section
variable [FiniteDimensional ℂ 𝔤] [IsKilling ℂ 𝔤] (ρ : 𝔤 →ₗ⁅ℂ⁆ Matrix ι ι ℂ)
theorem bounded_comparison_of_total_degree {Q : Submodule ℂ 𝔤} (h : ∀ x y : 𝔤, ⁅x, y⁆ ∈ Q) (x : 𝔤) : x ∈ Q := by
  obtain ⟨z, a, b⟩ := exists_invariant_lift_mod_submodule (LieAlgebra.ad ℂ 𝔤) (P := ⊤) le_top (fun x w _ => h x w) (m := x) trivial
  obtain rfl : z = 0 := is_killing_iff_ad_sq.1 ‹_› z fun y => by rw [← lie_skew, show ⁅⁅z, y⁆, z⁆ = 0 from a _, neg_zero]
  rwa [sub_zero] at b
variable {e : 𝔤} (h : ∀ x : 𝔤, ⁅e, ⁅e, ⁅e, x⁆⁆⁆ = 0)
include h
open Polynomial in
theorem exists_orthogonal_remainder : IsNilpotent (ρ e) := ⟨Fintype.card ι, by
  simpa using ClosedProjectiveEmbedding.aeval_pow_eq_zero_of_eigenvalue_roots (X := ρ e) (p := X) fun t v v0 wed_100 => by
    obtain ⟨d, Z, d0, -, tr, ev⟩ := ClosedProjectiveEmbedding.isolate_weight_component (X := ρ e) (𝒴 := Set.range ρ) (p := X ^ 3) (pow_ne_zero _ X_ne_zero) (by
      rintro _ ⟨x, rfl⟩
      rw [map_pow, aeval_X, ← map_zero ρ, ← h x, ρ.map_lie, ρ.map_lie, ρ.map_lie]; rfl)
      ((Submodule.mem_comap (f := ρ.toLinearMap)).1 (bounded_comparison_of_total_degree (fun x y => by
        exact Submodule.subset_span ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, (ρ.map_lie x y).symm⟩) e)) {t} (fun s a b c _ _ _ => by
          rwa [show b = 0 by simpa using c, add_zero]) rfl v0 wed_100
    have := ClosedProjectiveEmbedding.scaled_piece_mem_homogeneous_image (X := Z) ⊥ fun s w wei_121 hw => by simpa using ev s w wei_121 hw
    simpa [tr, d0.ne'] using this⟩
open IsNilpotent LinearMap in
theorem exists_aut_of_nilpotent_ad : ∃ φ : Matrix ι ι ℂ →ₐ[ℂ] Matrix ι ι ℂ, (∀ x, φ (ρ x) = ρ (x + ⁅e, x⁆ + (2 : ℂ)⁻¹ • ⁅e, ⁅e, x⁆⁆)) ∧
    ∀ c, c * ρ e = ρ e * c → φ c = c := by
  let δ : End ℂ (Matrix ι ι ℂ) := mulLeft ℂ (ρ e) - mulRight ℂ (ρ e)
  have k : ∀ x, δ (ρ x) = ρ ⁅e, x⁆ := fun x => (ρ.map_lie e x).symm
  have n : IsNilpotent δ := (commute_mulLeft_right _ _).isNilpotent_sub ((isNilpotent_mulLeft_iff ℂ _).2 (exists_orthogonal_remainder ρ h))
    ((isNilpotent_mulRight_iff ℂ _).2 (exists_orthogonal_remainder ρ h))
  have f : ∀ c, c * ρ e = ρ e * c → exp δ c = c := fun c z => by
    simpa using exp_smul_eq_sum (m := c) (k := 1) (by simp [δ, z]) n
  refine ⟨AlgHom.ofLinearMap (exp δ) (f 1 (by simp)) (End.exp_mul_of_derivation ℂ _ δ (fun x y => by
    simp only [δ, LinearMap.sub_apply, mulLeft_apply, mulRight_apply]; noncomm_ring) n), fun x => ?_, f⟩
  refine (exp_smul_eq_sum (m := ρ x) (k := 3) (by simp only [pow_three, End.smul_def, End.mul_apply, k, h, map_zero]) n).trans ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_two, End.smul_def, End.mul_apply, k, pow_zero, pow_one, map_add, map_smul,
    End.one_apply, ← Rat.cast_smul_eq_qsmul ℂ]
  norm_num
omit h
theorem centralizer_trivial_and_killing (i : Function.Injective ρ) (𝔥 : LieSubalgebra ℂ 𝔤) {𝔠 : Set (Matrix ι ι ℂ)} (c : ∀ a ∈ 𝔠, ∀ x, a * ρ x = ρ x * a)
    (g : ∀ x, ρ x ∈ Algebra.adjoin ℂ (ρ '' 𝔥 ∪ 𝔠)) : (∀ z : 𝔤, (∀ x ∈ 𝔥, ⁅z, x⁆ = 0) → z = 0) ∧ IsKilling ℂ 𝔥 := by
  have z0 : ∀ z : 𝔤, (∀ x ∈ 𝔥, ⁅z, x⁆ = 0) → z = 0 := fun z h => is_killing_iff_ad_sq.1 ‹_› z fun y => i (by
    rw [ρ.map_lie, map_zero]
    refine sub_eq_zero.2 (Algebra.commute_of_mem_adjoin_of_forall_mem_commute (g _) ?_).eq
    rintro _ (⟨x, m, rfl⟩ | m)
    · exact sub_eq_zero.1 ((ρ.map_lie _ _).symm.trans (by rw [h x m, map_zero]))
    · exact (c _ m z).symm)
  refine ⟨z0, ?_⟩
  let r : 𝔤 →ₗ⁅ℂ⁆ End ℂ (ι → ℂ) := Matrix.toLinAlgEquiv'.toAlgHom.toLieHom.comp ρ
  have i' : Function.Injective r := Matrix.toLinAlgEquiv'.injective.comp i
  let _ := LieRingModule.compLieHom (ι → ℂ) r
  have := LieModule.compLieHom (ι → ℂ) r
  suffices HasTrivialRadical ℂ 𝔥 from inferInstance
  refine (hasTrivialRadical_iff_no_abelian_ideals ℂ 𝔥).2 fun I _ => eq_bot_iff.2 fun x k => Subtype.ext (z0 _ fun z q => ?_)
  let J := I ⊓ lowerCentralSeries ℂ 𝔥 𝔥 1
  obtain ⟨C, p⟩ := (exists_uniform_distance_coefficient ℂ 𝔤 ‹_› (ι → ℂ)).1 ⟨(maxTrivSubmodule ℂ J (ι → ℂ)).toSubmodule, fun {x v} =>
    trace_span_of_paired_scalars (W := (maxTrivSubmodule ℂ J (ι → ℂ)).toSubmodule) (by
      rintro _ (⟨x, a, rfl⟩ | a) w b n
      · change ⁅n.1.1, ⁅x, w⁆⁆ = 0
        rw [leibniz_lie, show ⁅n.1.1, w⁆ = 0 from b n, lie_zero, add_zero]
        exact b ⟨_, lie_mem_left ℂ 𝔥 J _ ⟨x, a⟩ n.2⟩
      · change ρ n.1.1 *ᵥ _ = 0
        rw [mulVec_mulVec, ← c _ a, ← mulVec_mulVec, show ρ n.1.1 *ᵥ w = 0 from b n, mulVec_zero]) (g x) v⟩
  obtain rfl : C = ⊥ := by_contra fun n => by
    have := (LieSubmodule.nontrivial_iff_ne_bot ℂ 𝔤 _).2 n
    have : LieModule.IsNilpotent J C := (LieModule.isNilpotent_iff_forall' (R := ℂ)).2 fun x => polynomial_lift_specialization (M := C) (n := x.1) x.2.2
      fun y => congrArg Subtype.val (trivial_lie_zero I I ⟨_, x.2.1⟩ ⟨_, lie_mem_left ℂ 𝔥 I _ _ x.2.1⟩)
    have := nontrivial_max_triv_of_isNilpotent ℂ J C
    obtain ⟨v, v0⟩ := exists_ne (0 : maxTrivSubmodule ℂ J C)
    exact v0 (Subtype.ext (Subtype.ext (p.inf_eq_bot.le ⟨fun n => congrArg Subtype.val (v.2 n), v.1.2⟩)))
  exact i' ((LinearMap.ext fun v => (eq_top_of_isCompl_bot p).ge (LieSubmodule.mem_top v)
    ⟨⁅x, (⟨z, q⟩ : 𝔥)⁆, lie_mem_left ℂ 𝔥 I _ _ k, LieSubmodule.lie_mem_lie trivial trivial⟩).trans (map_zero _).symm)
end

def monodromy_comparison_condition (A B C : Submodule ℂ 𝔤) : Prop := ∀ a ∈ A, ∀ b ∈ B, ⁅a, b⁆ ∈ C
variable {A A' B B' C C' M Z E H : Submodule ℂ 𝔤} {V : LieSubalgebra ℂ 𝔤} {α α' : End ℂ 𝔤}
theorem monodromy_comparison_condition.symm (h : monodromy_comparison_condition A B C) : monodromy_comparison_condition B A C := fun b p a q => lie_skew b a ▸ neg_mem (h a q b p)
theorem monodromy_comparison_condition.mono (h : monodromy_comparison_condition A B C) (a : A' ≤ A) (b : B' ≤ B) (c : C ≤ C') : monodromy_comparison_condition A' B' C' := fun x p y q => c (h x (a p) y (b q))
theorem monodromy_comparison_condition.ana_100 (h : monodromy_comparison_condition A B C) (h' : monodromy_comparison_condition A' B C) : monodromy_comparison_condition (A ⊔ A') B C := fun a p b q => by
  obtain ⟨x, u, y, v, rfl⟩ := Submodule.mem_sup.1 p
  rw [add_lie]; exact add_mem (h x u b q) (h' y v b q)
theorem monodromy_comparison_condition.sup₂ (h : monodromy_comparison_condition A B C) (h' : monodromy_comparison_condition A B' C') : monodromy_comparison_condition A (B ⊔ B') (C ⊔ C') :=
  ((h.symm.mono le_rfl le_rfl le_sup_left).ana_100 (h'.symm.mono le_rfl le_rfl le_sup_right)).symm
theorem monodromy_comparison_condition.eq (h : monodromy_comparison_condition A B ⊥) {x b : 𝔤} (m : x ∈ A) (p : b ∈ B) (y : 𝔤) : ⁅x + y, b⁆ = ⁅y, b⁆ := by
  rw [add_lie, show ⁅x, b⁆ = 0 from h x m b p, zero_add]
theorem monodromy_comparison_condition.eq' (h : monodromy_comparison_condition A B ⊥) {x b : 𝔤} (m : x ∈ A) (p : b ∈ B) (y : 𝔤) : ⁅b, x + y⁆ = ⁅b, y⁆ := by
  rw [← lie_skew, h.eq m p, lie_skew]
structure LieEndomorphismCompatibility (M : Submodule ℂ 𝔤) (V : LieSubalgebra ℂ 𝔤) (α : End ℂ 𝔤) : Prop where
  hm : ∀ x y, α ⁅x, y⁆ = ⁅α x, α y⁆
  valuation_specialization_of_integral_generator : ∀ W, monodromy_comparison_condition M W W → ∀ w ∈ W, α w ∈ W
  exists_alg_equiv_of_fixed_values : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ρ : V →ₗ⁅ℂ⁆ Matrix ι ι ℂ), ∃ φ : Matrix ι ι ℂ →ₐ[ℂ] Matrix ι ι ℂ,
    (∀ x x' : V, x'.1 = α x → φ (ρ x) = ρ x') ∧ ∀ c, (∀ x, c * ρ x = ρ x * c) → φ c = c
theorem LieEndomorphismCompatibility.tendsto_of_flat_valuation_transfer : LieEndomorphismCompatibility M V 1 := ⟨fun _ _ => rfl, fun _ _ _ m => m, fun _ _ _ ρ => ⟨.id _ _,
  fun _ _ e => congrArg ρ (Subtype.ext e).symm, fun _ _ => rfl⟩⟩
theorem LieEndomorphismCompatibility.mul (v : monodromy_comparison_condition M V.toSubmodule V.toSubmodule) (h : LieEndomorphismCompatibility M V α) (h' : LieEndomorphismCompatibility M V α') : LieEndomorphismCompatibility M V (α * α') :=
  ⟨fun x y => (congrArg α (h'.hm x y)).trans (h.hm _ _), fun W w x m => h.valuation_specialization_of_integral_generator W w _ (h'.valuation_specialization_of_integral_generator W w x m), fun ι _ _ ρ => by
    obtain ⟨φ, a, b⟩ := h.exists_alg_equiv_of_fixed_values ι ρ
    obtain ⟨φ', a', b'⟩ := h'.exists_alg_equiv_of_fixed_values ι ρ
    exact ⟨φ.comp φ', fun x x' e => (congrArg φ (a' x ⟨_, h'.valuation_specialization_of_integral_generator _ v _ x.2⟩ rfl)).trans (a _ _ e),
      fun c e => (congrArg φ (b' c e)).trans (b c e)⟩⟩
theorem LieEndomorphismCompatibility.weighted_monomial_mem (v : monodromy_comparison_condition M V.toSubmodule V.toSubmodule) (h : LieEndomorphismCompatibility M V α) (h' : LieEndomorphismCompatibility M V α') (i : α * α' = 1) {a b : V} (e : a.1 = α' b)
    (σ : V →ₗ⁅ℂ⁆ Matrix ι ι ℂ) (s : ∀ x, ⁅a, x⁆ = x ∨ ⁅a, x⁆ = -x → σ x ^ 2 = 0) (x : V) (p : ⁅b, x⁆ = x ∨ ⁅b, x⁆ = -x) :
    σ x ^ 2 = 0 := by
  obtain ⟨φ, f, -⟩ := h.exists_alg_equiv_of_fixed_values ι σ
  have k : ⁅a.1, α' x⁆ = α' ⁅b, x⁆.1 := e ▸ (h'.hm _ _).symm
  rw [← f ⟨_, h'.valuation_specialization_of_integral_generator _ v _ x.2⟩ x (LinearMap.congr_fun i _).symm, ← map_pow, s _ (p.imp (fun p => Subtype.ext (k.trans (by rw [p])))
    fun p => Subtype.ext (k.trans (by rw [p]; exact map_neg _ _))), map_zero]

structure RationalBoxApproximation (Z E H : Submodule ℂ 𝔤) (V : LieSubalgebra ℂ 𝔤) : Prop where
  z : monodromy_comparison_condition Z (Z ⊔ (E ⊔ V.toSubmodule)) ⊥
  c : monodromy_comparison_condition E V.toSubmodule ⊥
  e : monodromy_comparison_condition E E E ∧ ∀ x ∈ E, (∀ y ∈ E, ⁅x, ⁅x, y⁆⁆ = 0) → x = 0
  h : monodromy_comparison_condition H H H ∧ H ≤ Z ⊔ (E ⊔ V.toSubmodule)
variable (Z E H V) in
def dependent_of_analytic_membership : Submodule ℂ 𝔤 := (E ⊔ V.toSubmodule) ⊓ (H ⊔ Z)
namespace RationalBoxApproximation
variable (s : RationalBoxApproximation Z E H V)
include s
theorem mixed_monomial_coordinate : monodromy_comparison_condition (Z ⊔ E) V.toSubmodule ⊥ := (s.z.mono le_rfl (le_sup_right.trans le_sup_right) le_rfl).ana_100 s.c
theorem monodromy_sup {W} (l : W ≤ V.toSubmodule) (w : monodromy_comparison_condition V.toSubmodule W W) : monodromy_comparison_condition (Z ⊔ (E ⊔ V.toSubmodule)) W W :=
  sup_assoc Z E V.toSubmodule ▸ (s.mixed_monomial_coordinate.mono le_rfl l bot_le).ana_100 w
theorem aeval_preserves_congruence : monodromy_comparison_condition (Z ⊔ (E ⊔ V.toSubmodule)) V.toSubmodule V.toSubmodule := s.monodromy_sup le_rfl fun _ a _ b => V.lie_mem a b
theorem mul_idempotent_both : monodromy_comparison_condition (Z ⊔ (E ⊔ V.toSubmodule)) E E := (s.z.mono le_rfl (le_sup_left.trans le_sup_right) bot_le).ana_100
  (s.e.1.ana_100 (s.c.symm.mono le_rfl le_rfl bot_le))
theorem prime_ideal_matrix_lift : monodromy_comparison_condition (Z ⊔ (E ⊔ V.toSubmodule)) Z Z := s.z.symm.mono le_rfl le_rfl bot_le
theorem power_series_lift_of_generators : monodromy_comparison_condition (H ⊔ Z) (dependent_of_analytic_membership Z E H V) (dependent_of_analytic_membership Z E H V ⊓ H) := fun a p b q =>
  have k : ⁅a, b⁆ ∈ H := (sup_bot_eq H).le ((s.h.1.ana_100 (s.z.mono le_rfl s.h.2 bot_le)).sup₂
    (s.z.symm.mono (sup_le s.h.2 le_sup_left) le_rfl le_rfl) a p b q.2)
  ⟨⟨s.mul_idempotent_both.sup₂ s.aeval_preserves_congruence a (sup_le s.h.2 le_sup_left p) b q.1, Submodule.mem_sup_left k⟩, k⟩
theorem toh {x v : 𝔤} (m : x ∈ H ⊔ Z) (p : v ∈ V) (q : x - v ∈ Z ⊔ E) : v ∈ dependent_of_analytic_membership Z E H V ⊔ E := by
  obtain ⟨z, a, e, b, r⟩ := Submodule.mem_sup.1 q
  rw [show v = e + v - e by abel]
  exact Submodule.sub_mem_sup ⟨Submodule.add_mem_sup b p, (show e + v = x - z by rw [← sub_add_cancel x v, ← r]; abel) ▸
    sub_mem m (Submodule.mem_sup_right a)⟩ b
def transfer_derivation_bounds : LieSubalgebra ℂ V := { (dependent_of_analytic_membership Z E H V ⊔ E).comap V.toSubmodule.subtype with
  lie_mem' := fun {x y} p q => by
    obtain ⟨a, u, b, v, r⟩ := Submodule.mem_sup.1 p
    change ⁅x.1, y.1⁆ ∈ dependent_of_analytic_membership Z E H V ⊔ E
    rw [show x.1 = b + a from r.symm.trans (add_comm _ _), s.c.eq v y.2]
    exact ((s.power_series_lift_of_generators.mono inf_le_right le_rfl inf_le_left).sup₂ (s.mul_idempotent_both.mono (inf_le_left.trans le_sup_right) le_rfl le_rfl)) a u _ q }
variable [FiniteDimensional ℂ 𝔤] [IsKilling ℂ V]
theorem split_frame_polynomial_bound {x : 𝔤} (m : x ∈ Z ⊔ (E ⊔ V.toSubmodule)) (h : ∀ y : 𝔤, ⁅x, ⁅x, ⁅x, y⁆⁆⁆ = 0)
    (a : ∀ y, α y = y + ⁅x, y⁆ + (2 : ℂ)⁻¹ • ⁅x, ⁅x, y⁆⁆) (b : ∀ x y, α ⁅x, y⁆ = ⁅α x, α y⁆) : LieEndomorphismCompatibility (Z ⊔ (E ⊔ V.toSubmodule)) V α :=
  ⟨b, fun W w y p => a y ▸ add_mem (add_mem p (w x m y p)) (W.smul_mem _ (w x m _ (w x m y p))), fun ι _ _ ρ => by
    obtain ⟨z, p, v, q, rfl⟩ := Submodule.mem_sup.1 ((sup_assoc Z E _).ge m)
    have k : ∀ y : V, ⁅z + v, y.1⁆ = ⁅(⟨v, q⟩ : V), y⁆.1 := fun y => s.mixed_monomial_coordinate.eq p y.2 v
    obtain ⟨φ, f, g⟩ := exists_aut_of_nilpotent_ad ρ (e := ⟨v, q⟩) fun y => Subtype.ext (by rw [← k, ← k, ← k]; exact h y)
    exact ⟨φ, fun y y' e => (f y).trans (congrArg ρ (Subtype.ext (by rw [e, a, k, k]; rfl))), fun c e => g c (e _)⟩⟩
theorem definable_eq {x : 𝔤} (p : x ∈ V) (q : x ∈ E) : x = 0 :=
  congrArg Subtype.val (is_killing_iff_ad_sq.1 ‹IsKilling ℂ V› ⟨x, p⟩ fun y => Subtype.ext (s.c x q _ (V.lie_mem p y.2)))
variable (rk : E ≤ Submodule.span ℂ {b | ∃ (ω : End ℂ 𝔤), ∃ a ∈ H, (∀ x w : 𝔤, ⁅x, ω w⁆ = ω ⁅x, w⁆) ∧ b = ω a})
  (linear_approximation_filter : (∀ z : V, (∀ x ∈ s.transfer_derivation_bounds, ⁅z, x⁆ = 0) → z = 0) ∧ IsKilling ℂ s.transfer_derivation_bounds)
include rk linear_approximation_filter
theorem ope_100 : (∀ x ∈ E ⊔ V.toSubmodule, (∀ w ∈ dependent_of_analytic_membership Z E H V, ⁅x, w⁆ = 0) → x = 0) ∧
    ∀ x ∈ dependent_of_analytic_membership Z E H V, (∀ w ∈ dependent_of_analytic_membership Z E H V, ⁅x, ⁅x, w⁆⁆ = 0) → x = 0 := by
  have shifted_commutator_sandwich_eq_zero : ∀ x ∈ E, (∀ w ∈ dependent_of_analytic_membership Z E H V, ⁅x, ⁅x, w⁆⁆ = 0) → x = 0 := fun x m h => s.e.2 x m fun y p =>
    (Submodule.span_le (p := LinearMap.ker (LieAlgebra.ad ℂ 𝔤 x ∘ₗ LieAlgebra.ad ℂ 𝔤 x))).2 (by
      rintro _ ⟨ω, a, u, o, rfl⟩
      obtain ⟨z, v, w, q, rfl⟩ := Submodule.mem_sup.1 (s.h.2 u)
      change ⁅x, ⁅x, _⁆⁆ = 0
      rw [o, o, s.z.eq' v (Submodule.mem_sup_right (Submodule.mem_sup_left m)),
        h w ⟨q, add_sub_cancel_left z w ▸ Submodule.sub_mem_sup u v⟩, map_zero]) (rk p)
  refine ⟨fun x m h => ?_, fun x m h => ?_⟩
  · obtain ⟨e, p, v, q, rfl⟩ := Submodule.mem_sup.1 m
    obtain rfl : v = 0 := congrArg Subtype.val (linear_approximation_filter.1 ⟨v, q⟩ fun y t => Subtype.ext (s.definable_eq (V.lie_mem q y.2) (by
      obtain ⟨a, u, b, o, r⟩ := Submodule.mem_sup.1 t
      change ⁅v, y.1⁆ ∈ E
      rw [← s.c.eq p y.2, show y.1 = a + b from r.symm, lie_add, h a u, zero_add]
      exact s.mul_idempotent_both _ (Submodule.mem_sup_right m) b o)))
    exact shifted_commutator_sandwich_eq_zero _ (add_mem p E.zero_mem) fun w t => by rw [h w t, lie_zero]
  · obtain ⟨e, p, v, q, rfl⟩ := Submodule.mem_sup.1 m.1
    obtain rfl : v = 0 := congrArg (·.1.1) (is_killing_iff_ad_sq.1 linear_approximation_filter.2 ⟨⟨v, q⟩, show v ∈ _ ⊔ E from
      add_sub_cancel_left e v ▸ Submodule.sub_mem_sup m p⟩ fun y =>
      Subtype.ext (Subtype.ext (s.definable_eq (V.lie_mem q (V.lie_mem q y.1.2)) (by
        obtain ⟨a, u, b, o, r⟩ := Submodule.mem_sup.1 y.2
        change ⁅v, ⁅v, y.1.1⁆⁆ ∈ E
        rw [← s.c.eq p (V.lie_mem q y.1.2), ← s.c.eq p y.1.2, show y.1.1 = a + b from r.symm, lie_add, lie_add, h a u, zero_add]
        exact s.mul_idempotent_both _ (Submodule.mem_sup_right m.1) _ (s.mul_idempotent_both _ (Submodule.mem_sup_right m.1) b o)))))
    exact shifted_commutator_sandwich_eq_zero _ (add_mem p E.zero_mem) h
theorem exists_spanning_field_generators : dependent_of_analytic_membership Z E H V ≤ H ∧ ∀ x ∈ Z ⊔ (E ⊔ V.toSubmodule), (∀ w ∈ dependent_of_analytic_membership Z E H V, ⁅x, w⁆ ∈ dependent_of_analytic_membership Z E H V) → x ∈ H ⊔ Z := by
  let S : LieSubalgebra ℂ 𝔤 := ⟨dependent_of_analytic_membership Z E H V, fun a b => (s.power_series_lift_of_generators _ a.2 _ b).1⟩
  have : IsKilling ℂ S := is_killing_iff_ad_sq.2 fun x a => Subtype.ext ((s.ope_100 rk linear_approximation_filter).2 _ x.2 fun y m => congrArg Subtype.val (a ⟨y, m⟩))
  refine ⟨fun x m => bounded_comparison_of_total_degree (𝔤 := S) (Q := H.comap S.toSubmodule.subtype) (fun a b => (s.power_series_lift_of_generators _ a.2.2 _ b.2).2) ⟨x, m⟩, fun x m h => ?_⟩
  obtain ⟨z, a, b⟩ := exists_invariant_lift_mod_submodule ((LieAlgebra.ad ℂ 𝔤).comp S.incl) (P := ⨅ w : S, (dependent_of_analytic_membership Z E H V).comap (LieAlgebra.ad ℂ 𝔤 w))
    (le_iInf fun w y p => S.lie_mem w.2 p) (fun w y p => (Submodule.mem_iInf _).1 p w) (m := x)
    ((Submodule.mem_iInf _).2 fun w => show ⁅w.1, x⁆ ∈ _ from lie_skew w.1 x ▸ neg_mem (h _ w.2))
  obtain ⟨u, p, v, q, rfl⟩ := Submodule.mem_sup.1 (sub_sub_cancel x z ▸ sub_mem m (Submodule.mem_sup_right b.1))
  obtain rfl := (s.ope_100 rk linear_approximation_filter).1 v q fun w t => by
    rw [← s.z.eq p (Submodule.mem_sup_right t.1), ← lie_skew, show ⁅w, u + v⁆ = 0 from a ⟨w, t⟩,
      neg_zero]
  exact sub_add_cancel x (u + 0) ▸ add_mem b.2 (Submodule.mem_sup_right (add_mem p Z.zero_mem))
end RationalBoxApproximation

theorem exists_quartic_duplication_matrix (fx : differential_locus_condition) [FiniteDimensional ℂ 𝔤] [IsKilling ℂ V] (s : RationalBoxApproximation Z E H V)
    (rk : E ≤ Submodule.span ℂ {b | ∃ (ω : End ℂ 𝔤), ∃ a ∈ H, (∀ x w : 𝔤, ⁅x, ω w⁆ = ω ⁅x, w⁆) ∧ b = ω a})
    {T : Type} {μ : T → 𝔤} {a : T → V} {R : V →ₗ⁅ℂ⁆ Matrix ι ι ℂ} (i : Function.Injective R) {j : Matrix ι ι ℂ} {c : T → Matrix ι ι ℂ}
    (m1 : ∀ t, μ t - a t ∈ Z ⊔ E ∧ ∀ y : 𝔤, ⁅μ t, ⁅μ t, ⁅μ t, y⁆⁆⁆ = ⁅μ t, y⁆)
    (ht : ∀ t, ∃ α α', LieEndomorphismCompatibility (Z ⊔ (E ⊔ V.toSubmodule)) V α ∧ LieEndomorphismCompatibility (Z ⊔ (E ⊔ V.toSubmodule)) V α' ∧ α * α' = 1 ∧ α' * α = 1 ∧
      ∀ w ∈ dependent_of_analytic_membership Z E H V, ⁅α (μ t), w⁆ ∈ dependent_of_analytic_membership Z E H V)
    (c1 : ∀ t, c t ∈ Algebra.adjoin ℂ {R (a t), j} ∧ ∀ x, c t * R x = R x * c t) (derivation_coordinate_eq_sum : ∀ x, j * R x = R x * j)
    (g : ∀ x, R x ∈ Algebra.adjoin ℂ (R '' s.transfer_derivation_bounds ∪ Set.range c))
    (un : ∀ m (σ : V →ₗ⁅ℂ⁆ transform_compatible m ℂ), WeightFiltrationSplitting (Set.range a) σ → ∀ x, R x ∈ Algebra.adjoin ℂ (R '' s.transfer_derivation_bounds ∪ {j}) →
      σ x ∈ Algebra.adjoin ℂ (σ '' s.transfer_derivation_bounds))
    (norm_bound_operator_action : ∃ (m : ℕ) (σ : V →ₗ⁅ℂ⁆ transform_compatible m ℂ), WeightFiltrationSplitting (Set.range a) σ ∧ Function.Injective σ)
    (gen : ∀ W ≤ V.toSubmodule, monodromy_comparison_condition V.toSubmodule W W → (∀ t, (a t).1 ∈ W) → V.toSubmodule ≤ W) {n : ℕ} (A : 𝔤 →ₗ⁅ℂ⁆ transform_compatible n ℂ)
    (nd : ∀ x : 𝔤, (∀ b ∈ Z ⊔ E, ⁅b, x⁆ = 0) → (∀ y : 𝔤, (∀ b ∈ Z ⊔ E, ⁅b, y⁆ = 0) → (A x * A y).trace = 0) → x = 0) :
    (∀ x ∈ dependent_of_analytic_membership Z E H V, (∀ w ∈ dependent_of_analytic_membership Z E H V, ⁅x, ⁅x, w⁆⁆ = 0) → x = 0) ∧ dependent_of_analytic_membership Z E H V ≤ H ∧
      (∀ x : 𝔤, (∀ b ∈ Z ⊔ E ⊔ dependent_of_analytic_membership Z E H V, ⁅x, b⁆ = 0) → ∀ b ∈ V, ⁅x, b⁆ = 0) ∧
      ∀ m (σ : V →ₗ⁅ℂ⁆ transform_compatible m ℂ), WeightFiltrationSplitting (Set.range a) σ → ∀ x, σ x ∈ Algebra.adjoin ℂ (σ '' s.transfer_derivation_bounds) := by
  have linear_approximation_filter := centralizer_trivial_and_killing R i s.transfer_derivation_bounds (Set.forall_mem_range.2 fun t => (c1 t).2) g
  choose α α' p p' e e' k using ht
  let ν : T → V := fun t => ⟨α t (a t), (p t).valuation_specialization_of_integral_generator _ s.aeval_preserves_congruence _ (a t).2⟩
  have n1 : ∀ t, α t (μ t) - ν t ∈ Z ⊔ E := fun t => map_sub (α t) _ _ ▸ (p t).valuation_specialization_of_integral_generator _ (s.prime_ideal_matrix_lift.sup₂ s.mul_idempotent_both) _ (m1 t).1
  have power_growth_estimate_of_le_pow : ∀ t, ν t ∈ s.transfer_derivation_bounds := fun t => s.toh ((s.exists_spanning_field_generators rk linear_approximation_filter).2 _ (sub_add_cancel (α t (μ t)) (ν t) ▸
    (sup_assoc Z E _).le (Submodule.add_mem_sup (n1 t) (ν t).2)) (k t)) (ν t).2 (n1 t)
  have polynomial_bound_by_sixth_power : ∀ t, (a t).1 = α' t (ν t) := fun t => (LinearMap.congr_fun (e' t) _).symm
  have level_subgroup_of_matrix_and_polynomial := fun m σ h x => un m σ h x (Algebra.adjoin_le (by
    rintro _ (q | ⟨t, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl q)
    obtain ⟨φ, f, f'⟩ := (p t).exists_alg_equiv_of_fixed_values ι R
    refine f' _ (c1 t).2 ▸ (Subalgebra.mem_comap _ φ _).1 (Algebra.adjoin_le ?_ (c1 t).1)
    rintro _ (rfl | rfl)
    · exact Algebra.subset_adjoin (Or.inl ⟨_, power_growth_estimate_of_le_pow t, (f _ _ rfl).symm⟩)
    · exact Algebra.subset_adjoin (Or.inr (f' _ derivation_coordinate_eq_sum))) (g x))
  refine ⟨(s.ope_100 rk linear_approximation_filter).2, (s.exists_spanning_field_generators rk linear_approximation_filter).1, fun x h b q => ?_, level_subgroup_of_matrix_and_polynomial⟩
  have d : LieGeneratingWeights s.transfer_derivation_bounds (Set.range ν) := ⟨Set.range_subset_iff.2 power_growth_estimate_of_le_pow, eq_top_iff.2 fun y _ => by
    have w : monodromy_comparison_condition V.toSubmodule ((LieSubmodule.lieSpan ℂ V (Set.range ν)).toSubmodule.map V.toSubmodule.subtype) _ :=
      fun u r => Set.forall_mem_image.2 fun z o => Submodule.mem_map_of_mem (f := V.toSubmodule.subtype)
        ((LieSubmodule.lieSpan ℂ V (Set.range ν)).lie_mem (x := ⟨u, r⟩) o)
    obtain ⟨z, o, r⟩ := gen _ (Submodule.map_subtype_le _ _) w (fun t => polynomial_bound_by_sixth_power t ▸ (p' t).valuation_specialization_of_integral_generator _ (s.monodromy_sup (Submodule.map_subtype_le _ _) w) _
      ⟨ν t, LieSubmodule.subset_lieSpan ⟨t, rfl⟩, rfl⟩) y.2
    exact Subtype.ext r ▸ o,
    norm_bound_operator_action.imp fun m => Exists.imp fun σ h => ⟨Set.forall_mem_range.2 fun t => (p t).weighted_monomial_mem s.aeval_preserves_congruence (p' t) (e t) (polynomial_bound_by_sixth_power t) σ (h.1 _ ⟨t, rfl⟩), h.2⟩,
    fun m σ h => level_subgroup_of_matrix_and_polynomial m σ (Set.forall_mem_range.2 fun t => (p' t).weighted_monomial_mem s.aeval_preserves_congruence (p t) (e' t) rfl σ (h _ ⟨t, rfl⟩))⟩
  let 𝔠 : LieSubalgebra ℂ 𝔤 := ⟨⟨⟨⟨{x | ∀ b ∈ Z ⊔ E, ⁅b, x⁆ = 0}, fun u v b o => by rw [lie_add, u b o, v b o, add_zero]⟩,
    fun b _ => lie_zero b⟩, fun r y u b o => by rw [lie_smul, u b o, smul_zero]⟩, fun u v b o => by
      rw [leibniz_lie, u b o, v b o, zero_lie, lie_zero, add_zero]⟩
  obtain ⟨_, l⟩ := (derived_is_killing_and_compl_center ℂ 𝔠 inferInstance n (A.comp 𝔠.incl)).2 fun r o => Subtype.ext (nd _ r.2 fun y u => o ⟨y, u⟩)
  let f₁ : V →ₗ⁅ℂ⁆ 𝔠 := LieSubalgebra.inclusion fun y u b o => s.mixed_monomial_coordinate b o y u
  let f : V →ₗ⁅ℂ⁆ derivedSeries ℂ 𝔠 1 := ⟨f₁.toLinearMap.codRestrict (derivedSeries ℂ 𝔠 1).toSubmodule fun x =>
    LieIdeal.derivedSeries_map_le 1 (LieIdeal.mem_map (eq_zero_of_orthogonal_brackets.ge trivial)), Subtype.ext (f₁.map_lie _ _)⟩
  have x1 : x ∈ 𝔠 := fun b o => by rw [← lie_skew, h b (Submodule.mem_sup_left o), neg_zero]
  obtain ⟨u, r, v, o, w⟩ := (LieSubmodule.mem_sup _ _ ⟨x, x1⟩).1 (l.sup_eq_top.ge trivial)
  have z : ∀ y, ⁅f y, (⟨u, r⟩ : derivedSeries ℂ 𝔠 1)⁆.1.1 = -⁅x, y.1⁆ := fun y => (congrArg Subtype.val
    (show ⁅f₁ y, u⁆ = ⁅f₁ y, (⟨x, x1⟩ : 𝔠)⁆ by rw [← w, lie_add, o, add_zero])).trans (lie_skew _ _).symm
  refine neg_eq_zero.1 ((z ⟨b, q⟩).symm.trans (congrArg (·.1.1) (fx _ V f _ _ d (Set.forall_mem_range.2 fun t => LinearMap.ext
    fun y => Subtype.ext (Subtype.ext ?_)) _ (fun y o => Subtype.ext (Subtype.ext ((z y).trans (neg_eq_zero.2
      (h _ ((sup_comm _ E).trans_le (sup_le_sup_right le_sup_right _) o)))))) _)))
  have l : ∀ y : derivedSeries ℂ 𝔠 1, ⁅f (ν t), y⁆.1.1 = ⁅α t (μ t), y.1.1⁆ := fun y =>
    (sub_eq_zero.1 ((sub_lie ..).symm.trans (y.1.2 _ (n1 t)))).symm
  simp only [pow_three, End.mul_apply, ad_apply, l]
  rw [show y.1.1 = α t (α' t y.1.1) from (LinearMap.congr_fun (e t) _).symm]
  simp only [← (p t).hm, (m1 t).2]

end finite_scale_index.BinaryPolynomial_1.PlaneCurveParametrizationData

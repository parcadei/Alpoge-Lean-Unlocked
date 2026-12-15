import P.IsHypersurfacePresentation_M09621
set_option autoImplicit false

noncomputable section
open estimate_le_of_index_le.ConvexCoordinateChart MvPolynomial
namespace ProjectiveVarieties_1.E.HomogeneousForms
open Nat.Partrec.Code in
theorem exists_uniform_auxiliary_parameters {E : ℕ → ℕ → ℕ} (h : Computable₂ E) : ∃ R : ℕ → ℕ → ℕ, Primrec₂ R ∧ ∀ σ k, (∀ n, R n (σ.pair k) ≠ 0 → R n (σ.pair k) - 1 = E σ k) ∧ ∃ n, R n (σ.pair k) ≠ 0 := by
  obtain ⟨c, e⟩ := exists_code.1 (Partrec.nat_iff.1 (h.comp (Computable.fst.comp Computable.unpair) (Computable.snd.comp Computable.unpair)).partrec)
  have m : ∀ x σ k, x ∈ c.eval (σ.pair k) ↔ x = E σ k := fun x σ k => by
    rw [e]
    exact Part.mem_some_iff.trans (by simp only [Nat.unpair_pair])
  refine ⟨fun n b => Encodable.encode (evaln n c b), Primrec.encode.comp (primrec_evaln.comp ((Primrec.fst.pair (Primrec.const c)).pair Primrec.snd)), fun σ k => ⟨fun n z => ?_, ?_⟩⟩
  · rcases (evaln n c (σ.pair k)).eq_none_or_eq_some with q | ⟨x, q⟩
    exacts [absurd (congrArg Encodable.encode q) z, (congrArg (Encodable.encode · - 1) q).trans ((m x σ k).1 (evaln_sound q))]
  · obtain ⟨n, q⟩ := evaln_complete.1 ((m _ σ k).2 rfl)
    exact ⟨n, (congrArg Encodable.encode (q : evaln n c (σ.pair k) = some (E σ k))).trans_ne (Nat.succ_ne_zero _)⟩
def hom_100 : ℕ → ℕ → ℕ
  | 0, c => c.unpair.1
  | i + 1, c => hom_100 i c.unpair.2
theorem le_of_index_le : Primrec fun e : ℕ => e.unpair.1 := Primrec.fst.comp Primrec.unpair
theorem mem_subfield_of_algebraic_sequence : Primrec fun e : ℕ => e.unpair.2 := Primrec.snd.comp Primrec.unpair
theorem primrec_homogeneous_vanishing_bound : ∀ i, Primrec (hom_100 i)
  | 0 => le_of_index_le
  | i + 1 => (primrec_homogeneous_vanishing_bound i).comp mem_subfield_of_algebraic_sequence
theorem exists_bounded_projection_code (n : ℕ) : ∃ B, Primrec B ∧ ∀ (σ : ℕ) (v : ℕ → ℕ), (∀ i, v i ≤ σ) → ∃ c ≤ B σ, ∀ i < n, hom_100 i c = v i := by
  induction n with
  | zero => exact ⟨_, .const 0, fun _ _ _ => ⟨0, le_rfl, fun i l => absurd l i.not_lt_zero⟩⟩
  | succ n ih =>
    obtain ⟨B, p, h⟩ := ih
    have q : Primrec fun σ => σ + B σ + 1 := Primrec.succ.comp (Primrec.nat_add.comp .id p)
    refine ⟨_, Primrec.nat_mul.comp q q, fun σ v l => ?_⟩
    obtain ⟨c, a, b⟩ := h σ (fun i => v (i + 1)) fun i => l _
    have : max (v 0) c + 1 ≤ σ + B σ + 1 := by have := l 0; omega
    refine ⟨(v 0).pair c, (Nat.pair_lt_max_add_one_sq _ _).le.trans ((sq _).trans_le (Nat.mul_le_mul this this)), ?_⟩
    rintro (_ | i) l
    · rw [hom_100, Nat.unpair_pair]
    · rw [hom_100, Nat.unpair_pair]
      exact b i (by omega)
theorem up {Γ : BoundedCoefficientFamily} {ι κ : Γ.α → Type} [∀ a, period_endomorphism_algebra (ι a)] [∀ a, period_endomorphism_algebra (κ a)] {v : ∀ a, ι a} (h : IsHypersurfacePresentation Γ v) : IsHypersurfacePresentation (Γ.reindex_sigma_of_admissible κ) fun z => v z.1 :=
  h.elim fun f h => ⟨fun e => f e.unpair.1, h.1.comp le_of_index_le, fun z => (h.2 z.1).trans (congrArg (fun p : ℕ × ℕ => f p.1) (Nat.unpair_pair _ _).symm)⟩
theorem exists_bounded_graph_polynomials (L : ArithmeticGraphSystem) (K : NormalLevelSubgroup) (chart_primitive_recursive : computable_uniform_bound_condition) (Q : (ℕ → ℕ) → (ℕ → ℂ) → ℕ → ℕ → Prop)
    (definable_of_prime_presentations : ∀ (Γ : BoundedCoefficientFamily) (v : Γ.α → ℕ → ℕ) k E, (∀ i, GeometricallyPrimeLinearPresentation Γ (v · i)) → GeometricallyPrimeLinearPresentation Γ k → GeometricallyPrimeLinearPresentation Γ E → DefinableFormula Γ fun a => Q (v a) (Γ.arr a) (k a) (E a)) (co : ∀ v t, ∃ k, ∀ E, Q v t k E)
    {E : ℕ → ℕ → ℕ} (hE : Computable₂ E) (n : ℕ) : ∃ G, Computable G ∧ ∀ (σ : ℕ) (v : ℕ → ℕ), (∀ i, v i ≤ σ) → ∃ v' : ℕ → ℕ, (∀ i < n, v' i = v i) ∧ ∀ t, ∃ k ≤ G σ, Q v' t k (E (v' 0) k) := by
  obtain ⟨R, exists_bounded_power_majorant, hR⟩ := exists_uniform_auxiliary_parameters hE
  obtain ⟨B, pB, hB⟩ := exists_bounded_projection_code n
  have power_growth_estimate_of_le_pow := fun u v a b => (K.num.1 (((top L).reindex_sigma_of_admissible fun _ => ℕ).reindex_sigma_of_admissible fun _ => ℕ) u v a b).1
  have c : GeometricallyPrimeLinearPresentation (((top L).reindex_sigma_of_admissible fun _ => ℕ).reindex_sigma_of_admissible fun _ => ℕ) fun w => w.1.1.1 := up (up (K.num.2.2.2.1 (top L)))
  have m : GeometricallyPrimeLinearPresentation (((top L).reindex_sigma_of_admissible fun _ => ℕ).reindex_sigma_of_admissible fun _ => ℕ) fun w => w.2 := (K.mor ((top L).reindex_sigma_of_admissible fun _ => ℕ) fun _ => ℕ).2.2.2.1
  have p : Primrec₂ fun c m : ℕ => R m.unpair.1 ((hom_100 0 c).pair m.unpair.2) := exists_bounded_power_majorant.comp (le_of_index_le.comp .snd) (Primrec₂.natPair.comp ((primrec_homogeneous_vanishing_bound 0).comp .fst) (mem_subfield_of_algebraic_sequence.comp .snd))
  have r := power_growth_estimate_of_le_pow _ _ c m _ p
  have f := definable_of_prime_presentations (((top L).reindex_sigma_of_admissible fun _ => ℕ).reindex_sigma_of_admissible fun _ => ℕ) (fun w i => hom_100 i w.1.1.1) _ _ (fun i => power_growth_estimate_of_le_pow _ _ c c (fun x _ => hom_100 i x) ((primrec_homogeneous_vanishing_bound i).comp .fst)) (power_growth_estimate_of_le_pow _ _ m m (fun x _ => x.unpair.2) (mem_subfield_of_algebraic_sequence.comp .fst))
    (power_growth_estimate_of_le_pow _ _ r r (fun x _ => x - 1) (Primrec.nat_sub.comp .fst (.const 1)))
  have z := (K.derivation_pairing_1.1 _ _ (fun _ => True) (K.derivation_pairing_1.2.1 _ _ ((K.num.1 _ _ _ r (power_growth_estimate_of_le_pow _ _ r r (fun _ _ => 0) (.const 0))).2.2.2 _ Primrec.eq))).1
  have g := (K.bdd ((top L).reindex_sigma_of_admissible fun _ => ℕ) (fun _ => Unit) (K.prime_power_move_estimate _ (fun _ => Unit) (fun _ => Unit) 0).1 (fun z => z.2) (K.mor (top L) fun _ => ℕ).2.2.2.1).1
    (fun z m => R m.unpair.1 ((hom_100 0 z.1.1).pair m.unpair.2) ≠ 0 ∧ Q (hom_100 · z.1.1) z.1.2 m.unpair.2 (R m.unpair.1 ((hom_100 0 z.1.1).pair m.unpair.2) - 1)) ((K.derivation_pairing_1.1 _ _ _ z).2 f)
  obtain ⟨G, cG, h⟩ := chart_primitive_recursive L (fun a M => ∃ m ≤ M, R m.unpair.1 ((hom_100 0 a.1).pair m.unpair.2) ≠ 0 ∧ Q (hom_100 · a.1) a.2 m.unpair.2 (R m.unpair.1 ((hom_100 0 a.1).pair m.unpair.2) - 1)) B pB g
    fun a => ⟨fun _ _ l ⟨b, x, y⟩ => ⟨b, x.trans l, y⟩, by
      obtain ⟨k, q⟩ := co (hom_100 · a.1) a.2
      obtain ⟨j, w⟩ := (hR (hom_100 0 a.1) k).2
      exact ⟨_, j.pair k, le_rfl, by rw [Nat.unpair_pair]; exact ⟨w, q _⟩⟩⟩
  refine ⟨G, cG, fun σ v l => ?_⟩
  obtain ⟨x, a, b⟩ := hB σ v l
  refine ⟨(hom_100 · x), b, fun t => ?_⟩
  obtain ⟨j, l, w, q⟩ := h σ (x, t) a
  rw [(hR _ _).1 _ w] at q
  exact ⟨_, j.unpair_right_le.trans l, q⟩
abbrev I (σ s N T : ℕ) := (Fin (s + 1) × (Fin σ → Option (Fin N))) ⊕ Fin T ⊕ Fin N × Fin N
def pow_100 (σ s N T : ℕ) (t : ℕ → ℂ) (i : I σ s N T) : ℂ := t (period_endomorphism_algebra.cd i)
theorem exists_auxiliary_polynomial_of_no_factor (K : NormalLevelSubgroup) (Γ : BoundedCoefficientFamily) (σ s N T : Γ.α → ℕ) (hσ : GeometricallyPrimeLinearPresentation Γ σ) (hN : GeometricallyPrimeLinearPresentation Γ N) :
    (complex_coordinate_families_condition (Γ.reindex_sigma_of_admissible fun a => Fin (s a + 1)) fun z => coefficient_ratio_formula fun w => pow_100 (σ z.1) (s z.1) (N z.1) (T z.1) (Γ.arr z.1) (.inl (z.2, w))) ∧
      (complex_coordinate_condition Γ fun a i => pow_100 (σ a) (s a) (N a) (T a) (Γ.arr a) (.inr (.inl i))) ∧ complex_coordinate_condition Γ fun a u => pow_100 (σ a) (s a) (N a) (T a) (Γ.arr a) (.inr (.inr u)) := by
  have l : ∀ {Δ : BoundedCoefficientFamily} {ι : Δ.α → Type} [∀ a, period_endomorphism_algebra (ι a)] {v : ∀ a, ι a}, IsHypersurfacePresentation Δ v → ∀ (κ : Δ.α → Type) [∀ a, period_endomorphism_algebra (κ a)],
      (IsHypersurfacePresentation Δ fun a => (.inl (v a) : ι a ⊕ κ a)) ∧ IsHypersurfacePresentation Δ fun a => (.inr (v a) : κ a ⊕ ι a) :=
    fun h κ _ => have q := ((K.prime_power_move_estimate _ _ κ 0).2.2.2.2.2.2.1 _ h).2; ⟨q.1, q.2.1⟩
  have p : ∀ {Δ : BoundedCoefficientFamily} {ι κ : Δ.α → Type} [∀ a, period_endomorphism_algebra (ι a)] [∀ a, period_endomorphism_algebra (κ a)] {v : ∀ a, ι a} {w : ∀ a, κ a}, IsHypersurfacePresentation Δ w → IsHypersurfacePresentation Δ v → IsHypersurfacePresentation Δ fun a => (v a, w a) :=
    fun h h' => ((K.prime_power_move_estimate _ _ _ 0).2.2.2.2.1 _).2 ⟨h', h⟩
  have t : ∀ (Δ : BoundedCoefficientFamily) (ι : Δ.α → Type) [∀ a, period_endomorphism_algebra (ι a)] (v : ∀ a, ι a), IsHypersurfacePresentation Δ v → IsTerm Δ fun a => Δ.arr a (period_endomorphism_algebra.cd (v a)) := fun Δ ι _ v h => K.homogeneous_term_weight.2.2.1 Δ (fun a => period_endomorphism_algebra.cd (v a)) h
  refine ⟨((K.cont_diff_and_polynomial_of_linear_generators (Γ.reindex_sigma_of_admissible fun a => Fin (s a + 1)) (fun z => Fin (N z.1)) ((K.prime_power_move_estimate _ (fun _ => Unit) (fun _ => Unit) _).2.1 (up hN))).1 (fun z => σ z.1) (up hσ)).2.1 _ ?_, ?_, ?_⟩
  · have a := (K.mor (Γ.reindex_sigma_of_admissible fun a => Fin (s a + 1)) fun z => Fin (σ z.1) → Option (Fin (N z.1))).2.2.2.1
    have b := p a (up (K.mor Γ fun a => Fin (s a + 1)).2.2.2.1)
    exact (t _ _ _ (l b fun w => Fin (T w.1.1) ⊕ Fin (N w.1.1) × Fin (N w.1.1)).1 :)
  · have a := (l (K.mor Γ fun a => Fin (T a)).2.2.2.1 fun w => Fin (N w.1) × Fin (N w.1)).1
    exact (t _ _ _ (l a fun w => Fin (s w.1 + 1) × (Fin (σ w.1) → Option (Fin (N w.1)))).2 :)
  · have a := (l (K.mor Γ fun a => Fin (N a) × Fin (N a)).2.2.2.1 fun w => Fin (T w.1)).2
    exact (t _ _ _ (l a fun w => Fin (s w.1 + 1) × (Fin (σ w.1) → Option (Fin (N w.1)))).2 :)
theorem exists_theta_mem_mul_with_smul_identity (L : ArithmeticGraphSystem) (K : NormalLevelSubgroup) {σ s N T : ℕ} (G : Fin (s + 1) → MvPolynomial (Fin N) ℂ) (h : ∀ j, (G j).totalDegree ≤ σ) (y : Fin T → ℂ) (g : Fin N → Fin N → ℂ) :
    ∃ t, G = (fun j => coefficient_ratio_formula fun w => pow_100 σ s N T t (.inl (j, w))) ∧ y = (fun i => pow_100 σ s N T t (.inr (.inl i))) ∧ g = fun i j => pow_100 σ s N T t (.inr (.inr (i, j))) := by
  have n : ∀ c : ℕ, GeometricallyPrimeLinearPresentation (top L) fun _ => c := fun c => ⟨_, .const c, fun _ => rfl⟩
  choose c e using fun j => (((K.cont_diff_and_polynomial_of_linear_generators (top L) (fun _ => Fin N) ((K.prime_power_move_estimate _ (fun _ => Unit) (fun _ => Unit) _).2.1 (n N))).1 _ (n σ)).1 (0, 0) (G j)).1 (h j)
  have q : ∀ x : I σ s N T → ℂ, pow_100 σ s N T (Function.extend period_endomorphism_algebra.cd x 0) = x := fun x => funext fun i => period_endomorphism_algebra.inj.extend_apply x 0 i
  refine ⟨Function.extend period_endomorphism_algebra.cd (Sum.elim (fun p => c p.1 p.2) (Sum.elim y fun u => g u.1 u.2) : I σ s N T → ℂ) 0, ?_⟩
  rw [q]
  exact ⟨funext e, rfl, rfl⟩
end ProjectiveVarieties_1.E.HomogeneousForms

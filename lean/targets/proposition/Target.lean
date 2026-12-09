import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.SetTheory.Cardinal.Finite

/-- Every nonempty proper prefix differs from the suffix of the same length. -/
def KriepkeCycles.BifixFree {m : ℕ} (w : Fin m → ZMod 2) : Prop :=
  ∀ (l : ℕ) (_ : 0 < l) (hlt : l < m), ∃ a : Fin l,
    w ⟨a.val, a.isLt.trans hlt⟩ ≠ w ⟨m - l + a.val, by omega⟩

/-- Flip the bit at a site exactly when the word matches the following bits. -/
def KriepkeCycles.update {n m : ℕ} (w : Fin m → ZMod 2)
    (x : ZMod n → ZMod 2) (s : ZMod n) : ZMod 2 :=
  x s + if ∀ r : Fin m, x (s + 1 + (r.val : ZMod n)) = w r then 1 else 0

/-- The reference word with a single 1 in its last position. -/
def KriepkeCycles.referenceWord (m : ℕ) (r : Fin m) : ZMod 2 :=
  if r.val + 1 = m then 1 else 0

/-- The range of the orbit map counts each cycle once, regardless of starting point. -/
noncomputable def KriepkeCycles.cycleCount {X : Type} (f : X → X) (d : ℕ) : ℕ :=
  Nat.card (Set.range (fun x : {x : X // Function.minimalPeriod f x = d} =>
    Function.periodicOrbit f x.val))

/-- Kriepke's Conjecture 7.28, arXiv:2611.41513v1. -/
def wishpool_target_prop : Prop :=
  ∀ (n m : ℕ), 0 < n → 2 ≤ m →
    ∀ w : Fin m → ZMod 2, KriepkeCycles.BifixFree w →
      ∀ d : ℕ, 0 < d →
        KriepkeCycles.cycleCount (KriepkeCycles.update (n := n) w) d =
          KriepkeCycles.cycleCount
            (KriepkeCycles.update (n := n) (KriepkeCycles.referenceWord m)) d

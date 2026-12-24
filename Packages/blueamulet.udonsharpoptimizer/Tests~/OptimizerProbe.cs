using UdonSharp;
using UnityEngine;

/// <summary>
/// Cases an optimizer must not change. Not compiled where it is (Unity skips folders ending in ~): copy it into Assets, give it a
/// program asset, put it on an active object and enter play mode. It logs "none" when everything is right.
/// </summary>
[UdonBehaviourSyncMode(BehaviourSyncMode.None)]
public class OptimizerProbe : UdonSharpBehaviour
{
    private string failed = "";
    private bool started;
    private int seed = 5, gotI, busyI, slept, woke;
    private float gotF, busyF;
    private Vector3 kept = new Vector3(3f, 4f, 0f), gotV, busyV;
    private Bounds box;
    private bool gotB;

    private void Start()
    {
        started = true;

        // OnDisable and OnEnable of this very program run inside these calls
        AcrossSetActive(false);
        Is(GotIt(), "values across SetActive(false)");
        AcrossSetActive(true);
        Is(GotIt(), "values across SetActive(true)");
        AcrossEnabled(false);
        Is(GotIt(), "values across enabled = false");
        AcrossEnabled(true);
        Is(GotIt(), "values across enabled = true");

        // A copy written to and never read again is still a copy
        WriteToCopy();
        Is(box.size == Vector3.one, "a struct written through its copy");

        // A result beside an out value nobody reads, both of one type
        UnreadOut();
        Is(gotB, "a result beside an unread out");

        Debug.Log("[OptimizerProbe] failed: " + (failed == "" ? "none" : failed));
    }

    private void Is(bool right, string what)
    {
        if (!right) failed += what + "; ";
    }

    private bool GotIt()
    {
        return gotI == seed * 7 + 1 && gotF == seed * 1.5f + 1f && gotV == kept * 3f;
    }

    private void AcrossSetActive(bool on)
    {
        int k = seed * 7;
        float h = seed * 1.5f;
        Vector3 v = kept * 2f;
        gameObject.SetActive(on);
        gotI = k + 1;
        gotF = h + 1f;
        gotV = v + kept;
    }

    private void AcrossEnabled(bool on)
    {
        int k = seed * 7;
        float h = seed * 1.5f;
        Vector3 v = kept * 2f;
        enabled = on;
        gotI = k + 1;
        gotF = h + 1f;
        gotV = v + kept;
    }

    private void OnDisable()
    {
        if (!started) return;
        int a = slept * 3;
        float f = slept * 9f;
        Vector3 v = kept * 7f;
        busyI = a + 2;
        busyF = f + 2f;
        busyV = v + kept;
        slept++;
    }

    private void OnEnable()
    {
        if (!started) return;
        int a = woke * 3;
        float f = woke * 9f;
        Vector3 v = kept * 7f;
        busyI = a + 2;
        busyF = f + 2f;
        busyV = v + kept;
        woke++;
    }

    private void WriteToCopy()
    {
        box = new Bounds(Vector3.zero, Vector3.one);
        Bounds b = box;
        b.extents = new Vector3(4f, 4f, 4f);
    }

    private void UnreadOut()
    {
        bool value;
        bool result = bool.TryParse("False", out value);
        gotB = result;
    }
}

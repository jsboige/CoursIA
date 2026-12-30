Task<int> t = Task.Delay(100).ContinueWith(_ => 1);
var v = t.Result;   // AGENTGUARD001 attendu ici
Console.WriteLine(v);
